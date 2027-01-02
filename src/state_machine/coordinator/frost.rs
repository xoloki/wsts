use hashbrown::{HashMap, HashSet};
use std::collections::BTreeMap;
use tracing::{debug, info, warn};

use crate::{
    common::{check_party_public_shares, PublicNonce, Signature, SignatureShare},
    compute,
    curve::{ecdsa, point::Point},
    net::{
        dkg_private_shares_digest, dkg_public_shares_digest, DkgBegin, DkgEnd, DkgEndBegin,
        DkgPrivateBegin, DkgPrivateShares, DkgPrivateSharesDone, DkgPublicShares,
        DkgPublicSharesDone, DkgStatus, Message, NonceRequest, NonceResponse, Packet, Signable,
        SignatureShareRequest, SignatureType, WIRE_VERSION,
    },
    state_machine::{
        coordinator::{
            private_shares_refusal, shares_are_for_nonces, Config, Coordinator as CoordinatorTrait,
            Error, KeyState, SavedState, SignRoundInfo, State,
        },
        DkgError, OperationResult, SignError, SignRound, StateMachine,
    },
    taproot::SchnorrProof,
    traits::Aggregator as AggregatorTrait,
};

/// The coordinator for the FROST algorithm
#[derive(Clone, Debug, PartialEq)]
pub struct Coordinator<Aggregator: AggregatorTrait> {
    /// common config fields
    config: Config,
    /// current DKG round ID
    pub current_dkg_id: u64,
    /// current signing round ID
    current_sign_id: u64,
    /// current signing iteration ID
    current_sign_iter_id: u64,
    dkg_public_shares: BTreeMap<u32, DkgPublicShares>,
    /// signers whose DkgPublicSharesDoneAck carried a different public shares digest
    dkg_public_shares_mismatched_signer_ids: HashSet<u32>,
    /// digest of the public shares accepted when DkgPublicSharesDone was sent
    dkg_public_shares_digest: [u8; 32],
    dkg_private_shares: BTreeMap<u32, DkgPrivateShares>,
    /// digest of the private shares accepted when DkgPrivateSharesDone was sent
    dkg_private_shares_digest: [u8; 32],
    /// signers whose DkgPrivateSharesDoneAck carried a different private shares digest
    dkg_private_shares_mismatched_signer_ids: HashSet<u32>,
    dkg_end_messages: BTreeMap<u32, DkgEnd>,
    /// the key this coordinator signs under; only a successful DKG round replaces it
    key: Option<KeyState>,
    public_nonces: BTreeMap<u32, NonceResponse>,
    signature_shares: BTreeMap<u32, Vec<SignatureShare>>,
    signature: Option<Signature>,
    schnorr_proof: Option<SchnorrProof>,
    /// which signers we're currently waiting on
    pub ids_to_await: HashSet<u32>,
    /// the bytes that we're signing
    pub message: Vec<u8>,
    /// current state of the state machine
    pub state: State,
    /// Aggregator object
    aggregator: Aggregator,
    /// coordinator public key
    pub coordinator_public_key: Option<ecdsa::PublicKey>,
}

impl<Aggregator: AggregatorTrait> Coordinator<Aggregator> {
    /// Process the message inside the passed packet
    pub fn process_message(
        &mut self,
        packet: &Packet,
    ) -> Result<(Option<Packet>, Option<OperationResult>), Error> {
        if packet.version != WIRE_VERSION {
            return Err(Error::PacketVersion {
                received: packet.version,
                expected: WIRE_VERSION,
            });
        }
        if self.config.verify_packet_sigs {
            let Some(coordinator_public_key) = self.coordinator_public_key else {
                return Err(Error::MissingCoordinatorPublicKey);
            };
            if !packet.verify(&self.config.public_keys, &coordinator_public_key) {
                return Err(Error::InvalidPacketSignature);
            }
        }
        // A new signing request for the held key, from another coordinator, abandons the DKG round
        // in progress, as `start_signing_round` does for our own
        if let Message::NonceRequest(nonce_request) = &packet.msg {
            if self.state.is_dkg() && self.is_new_signing_round(nonce_request) {
                warn!(
                    dkg_id = %self.current_dkg_id,
                    state = ?self.state,
                    "Abandoning the DKG round in progress to sign under the held key"
                );
                self.clear_dkg_round();
                self.state = State::Idle;
            }
        }
        loop {
            match self.state.clone() {
                State::Idle => {
                    // Did we receive a coordinator message?
                    if let Message::DkgBegin(dkg_begin) = &packet.msg {
                        if dkg_begin.dkg_id <= self.highest_dkg_id() {
                            // An old or repeated round; round ids only go up
                            warn!(
                                dkg_id = %dkg_begin.dkg_id,
                                highest = %self.highest_dkg_id(),
                                "DkgBegin ignored: dkg_id not above the current round and key"
                            );
                            return Ok((None, None));
                        }
                        // use dkg_id from DkgBegin
                        let packet = self.start_dkg_round(Some(dkg_begin.dkg_id))?;
                        return Ok((Some(packet), None));
                    } else if let Message::NonceRequest(nonce_request) = &packet.msg {
                        self.signing_key()?;
                        if !self.is_new_signing_round(nonce_request) {
                            // An old or repeated request, or one for another key
                            warn!(
                                dkg_id = %nonce_request.dkg_id,
                                sign_id = %nonce_request.sign_id,
                                sign_iter_id = %nonce_request.sign_iter_id,
                                "NonceRequest ignored: not a new signing round under the held key"
                            );
                            return Ok((None, None));
                        }
                        // use the ids from NonceRequest
                        let packet = self.begin_signing_round(
                            nonce_request.message.as_slice(),
                            nonce_request.signature_type,
                            SignRound::from(nonce_request),
                        )?;
                        return Ok((Some(packet), None));
                    }
                    return Ok((None, None));
                }
                State::DkgPublicDistribute => {
                    let packet = self.start_public_shares()?;
                    return Ok((Some(packet), None));
                }
                State::DkgPublicGather => {
                    if let Err(error) = self.gather_public_shares(packet) {
                        if let Error::DkgPublicSharesInvalid(signer_id) = error {
                            return Ok((
                                None,
                                Some(OperationResult::DkgError(DkgError::DkgPublicSharesInvalid(
                                    signer_id,
                                ))),
                            ));
                        }
                        return Err(error);
                    }
                    if self.state == State::DkgPublicGather {
                        // We need more data
                        return Ok((None, None));
                    }
                }
                State::DkgPublicSharesDoneDistribute => {
                    let packet = self.send_public_shares_done()?;
                    return Ok((Some(packet), None));
                }
                State::DkgPublicSharesDoneGather => {
                    if let Err(error) = self.gather_public_shares_done_ack(packet) {
                        if let Error::DkgPublicSharesMismatch(signer_ids) = error {
                            return Ok((
                                None,
                                Some(OperationResult::DkgError(
                                    DkgError::DkgPublicSharesMismatch(signer_ids),
                                )),
                            ));
                        }
                        return Err(error);
                    }
                    if self.state == State::DkgPublicSharesDoneGather {
                        // We need more data
                        return Ok((None, None));
                    }
                }
                State::DkgPrivateDistribute => {
                    let packet = self.start_private_shares()?;
                    return Ok((Some(packet), None));
                }
                State::DkgPrivateGather => {
                    if let Err(error) = self.gather_private_shares(packet) {
                        if let Error::DkgPrivateSharesInvalid(signer_id) = error {
                            return Ok((
                                None,
                                Some(OperationResult::DkgError(
                                    DkgError::DkgPrivateSharesInvalid(signer_id),
                                )),
                            ));
                        }
                        return Err(error);
                    }
                    if self.state == State::DkgPrivateGather {
                        // We need more data
                        return Ok((None, None));
                    }
                }
                State::DkgPrivateSharesDoneDistribute => {
                    let packet = self.send_private_shares_done()?;
                    return Ok((Some(packet), None));
                }
                State::DkgPrivateSharesDoneGather => {
                    if let Err(error) = self.gather_private_shares_done_ack(packet) {
                        if let Error::DkgPrivateSharesMismatch(signer_ids) = error {
                            return Ok((
                                None,
                                Some(OperationResult::DkgError(
                                    DkgError::DkgPrivateSharesMismatch(signer_ids),
                                )),
                            ));
                        }
                        return Err(error);
                    }
                    if self.state == State::DkgPrivateSharesDoneGather {
                        // We need more data
                        return Ok((None, None));
                    }
                }
                State::DkgEndDistribute => {
                    let packet = self.start_dkg_end()?;
                    return Ok((Some(packet), None));
                }
                State::DkgEndGather => {
                    if let Err(error) = self.gather_dkg_end(packet) {
                        if let Error::DkgFailure {
                            reported_failures,
                            malicious_signers,
                        } = error
                        {
                            return Ok((
                                None,
                                Some(OperationResult::DkgError(DkgError::DkgEndFailure {
                                    reported_failures,
                                    malicious_signers,
                                })),
                            ));
                        } else {
                            return Err(error);
                        }
                    }
                    if self.state == State::DkgEndGather {
                        // We need more data
                        return Ok((None, None));
                    } else if self.state == State::Idle {
                        // We are done with the DKG round! Return the operation result
                        return Ok((
                            None,
                            Some(OperationResult::Dkg(
                                self.get_aggregate_public_key()
                                    .ok_or(Error::MissingAggregatePublicKey)?,
                            )),
                        ));
                    }
                }
                State::NonceRequest(signature_type) => {
                    let packet = self.request_nonces(signature_type)?;
                    return Ok((Some(packet), None));
                }
                State::NonceGather(signature_type) => {
                    self.gather_nonces(packet, signature_type)?;
                    if self.state == State::NonceGather(signature_type) {
                        // We need more data
                        return Ok((None, None));
                    }
                }
                State::SigShareRequest(signature_type) => {
                    let packet = self.request_sig_shares(signature_type)?;
                    return Ok((Some(packet), None));
                }
                State::SigShareGather(signature_type) => {
                    if let Err(e) = self.gather_sig_shares(packet, signature_type) {
                        return Ok((
                            None,
                            Some(OperationResult::SignError(SignError::Coordinator(e))),
                        ));
                    }
                    if self.state == State::SigShareGather(signature_type) {
                        // We need more data
                        return Ok((None, None));
                    } else if self.state == State::Idle {
                        // We are done with the DKG round! Return the operation result
                        if let SignatureType::Taproot(_) = signature_type {
                            let schnorr_proof = self
                                .schnorr_proof
                                .as_ref()
                                .ok_or(Error::MissingSchnorrProof)?;
                            return Ok((
                                None,
                                Some(OperationResult::SignTaproot(SchnorrProof {
                                    r: schnorr_proof.r,
                                    s: schnorr_proof.s,
                                })),
                            ));
                        } else if let SignatureType::Schnorr = signature_type {
                            let schnorr_proof = self
                                .schnorr_proof
                                .as_ref()
                                .ok_or(Error::MissingSchnorrProof)?;
                            return Ok((
                                None,
                                Some(OperationResult::SignSchnorr(SchnorrProof {
                                    r: schnorr_proof.r,
                                    s: schnorr_proof.s,
                                })),
                            ));
                        } else {
                            let signature =
                                self.signature.as_ref().ok_or(Error::MissingSignature)?;
                            return Ok((
                                None,
                                Some(OperationResult::Sign(Signature {
                                    R: signature.R,
                                    z: signature.z,
                                })),
                            ));
                        }
                    }
                }
            }
        }
    }

    /// Clear everything a DKG round accumulates.  The key is not round state and is untouched.
    fn clear_dkg_round(&mut self) {
        self.dkg_public_shares.clear();
        self.dkg_public_shares_mismatched_signer_ids.clear();
        self.dkg_public_shares_digest = Default::default();
        self.dkg_private_shares.clear();
        self.dkg_private_shares_digest = Default::default();
        self.dkg_private_shares_mismatched_signer_ids.clear();
        self.dkg_end_messages.clear();
    }

    /// The highest DKG round id this coordinator has seen: the round in progress or last run, or
    /// the round that produced the key, whichever is greater.  A new round must be above it.
    fn highest_dkg_id(&self) -> u64 {
        self.key.as_ref().map_or(self.current_dkg_id, |key| {
            self.current_dkg_id.max(key.dkg_id)
        })
    }

    /// The signers a DKG round builds the key over, as sent in `DkgEndBegin`
    fn dkg_end_signer_ids(&self) -> Vec<u32> {
        (0..self.config.num_signers).collect()
    }

    /// Whether another coordinator's signing request is for the key this one holds, and above the
    /// last signing round under it.  Anything else could be an old request sent again.
    fn is_new_signing_round(&self, nonce_request: &NonceRequest) -> bool {
        let last = SignRound {
            sign_id: self.current_sign_id,
            sign_iter_id: self.current_sign_iter_id,
        };
        self.key
            .as_ref()
            .is_some_and(|key| key.dkg_id == nonce_request.dkg_id)
            && SignRound::from(nonce_request) > last
    }

    /// Start signing round `round` under the held key, abandoning any DKG round in progress.  The
    /// caller has checked that it is above the last one.
    fn begin_signing_round(
        &mut self,
        message: &[u8],
        signature_type: SignatureType,
        round: SignRound,
    ) -> Result<Packet, Error> {
        if self.state.is_dkg() {
            warn!(
                dkg_id = %self.current_dkg_id,
                state = ?self.state,
                "Abandoning the DKG round in progress to sign under the held key"
            );
            self.clear_dkg_round();
            self.state = State::Idle;
        }
        self.can_move_to(&State::NonceRequest(signature_type))?;
        self.message = message.to_vec();
        self.current_sign_id = round.sign_id;
        self.current_sign_iter_id = round.sign_iter_id;
        info!("Starting signing round {}", self.current_sign_id);
        self.move_to(State::NonceRequest(signature_type))?;
        self.request_nonces(signature_type)
    }

    /// The key to sign under, or `MissingAggregatePublicKey` if there is none
    fn signing_key(&self) -> Result<&KeyState, Error> {
        self.key.as_ref().ok_or(Error::MissingAggregatePublicKey)
    }

    /// Ask signers to send DKG public shares
    pub fn start_public_shares(&mut self) -> Result<Packet, Error> {
        self.clear_dkg_round();
        self.ids_to_await = (0..self.config.num_signers).collect();
        info!(
            dkg_id = %self.current_dkg_id,
            "Starting Public Share Distribution"
        );
        let dkg_begin = DkgBegin {
            dkg_id: self.current_dkg_id,
            key_dkg_id: self.key.as_ref().map(|key| key.dkg_id),
        };

        let dkg_begin_packet = Packet {
            version: WIRE_VERSION,
            sig: dkg_begin.sign(&self.config.message_private_key)?,
            msg: Message::DkgBegin(dkg_begin),
        };
        self.move_to(State::DkgPublicGather)?;
        Ok(dkg_begin_packet)
    }

    /// Ask signers to send DKG private shares
    pub fn start_private_shares(&mut self) -> Result<Packet, Error> {
        self.ids_to_await = (0..self.config.num_signers).collect();
        info!(
            dkg_id = %self.current_dkg_id,
            "Starting Private Share Distribution"
        );
        let dkg_begin = DkgPrivateBegin {
            dkg_id: self.current_dkg_id,
            key_ids: (1..self.config.num_keys + 1).collect(),
            signer_ids: (0..self.config.num_signers).collect(),
            public_shares_digest: self.dkg_public_shares_digest,
        };
        let dkg_private_begin_msg = Packet {
            version: WIRE_VERSION,
            sig: dkg_begin.sign(&self.config.message_private_key)?,
            msg: Message::DkgPrivateBegin(dkg_begin),
        };
        self.move_to(State::DkgPrivateGather)?;
        Ok(dkg_private_begin_msg)
    }

    /// Ask signers to compute secrets and send DKG end
    pub fn start_dkg_end(&mut self) -> Result<Packet, Error> {
        self.ids_to_await = (0..self.config.num_signers).collect();
        info!(
            dkg_id = %self.current_dkg_id,
            "Starting DKG End Distribution"
        );
        let dkg_begin = DkgEndBegin {
            dkg_id: self.current_dkg_id,
            key_ids: (0..self.config.num_keys).collect(),
            signer_ids: self.dkg_end_signer_ids(),
            private_shares_digest: self.dkg_private_shares_digest,
        };
        let dkg_end_begin_msg = Packet {
            version: WIRE_VERSION,
            sig: dkg_begin.sign(&self.config.message_private_key)?,
            msg: Message::DkgEndBegin(dkg_begin),
        };
        self.move_to(State::DkgEndGather)?;
        Ok(dkg_end_begin_msg)
    }

    fn gather_public_shares(&mut self, packet: &Packet) -> Result<(), Error> {
        if let Message::DkgPublicShares(dkg_public_shares) = &packet.msg {
            if dkg_public_shares.dkg_id != self.current_dkg_id {
                return Err(Error::BadDkgId(
                    dkg_public_shares.dkg_id,
                    self.current_dkg_id,
                ));
            }

            // check that the signer_id exists in the config
            let signer_public_keys = &self.config.public_keys.signers;
            if !signer_public_keys.contains_key(&dkg_public_shares.signer_id) {
                warn!(signer_id = %dkg_public_shares.signer_id, "No public key in config");
                return Ok(());
            };

            let have_shares = self
                .dkg_public_shares
                .contains_key(&dkg_public_shares.signer_id);

            if have_shares {
                info!(signer_id = %dkg_public_shares.signer_id, "received duplicate DkgPublicShares");
                return Ok(());
            }

            // The signers ignore a message whose key exchange proof is bad, so accepting it would
            // leave them all waiting for it.  Fail the round, as below.
            if !dkg_public_shares.kex_verify() {
                warn!(
                    signer_id = %dkg_public_shares.signer_id,
                    "DkgPublicShares rejected: bad kex_proof"
                );
                self.move_to(State::Idle)?;
                return Err(Error::DkgPublicSharesInvalid(dkg_public_shares.signer_id));
            }

            // Validate at receipt, and reject the whole message on any malformed commitment.
            // Nothing here reaches the key: `dkg_end_gathered` builds the key from the round's
            // public shares and checks them again, and installs it only if the round succeeds.
            let threshold: usize = self
                .config
                .threshold
                .try_into()
                .map_err(Error::TryFromInt)?;
            // A party has one polynomial commitment, sent by the signer that owns the party.  The
            // signers ignore a message with a commitment for a party its sender doesn't own, and
            // accepting it here would let the sender replace another party's commitment.
            let mut party_ids = HashSet::new();
            for (party_id, comm) in &dkg_public_shares.comms {
                let refused = if !Aggregator::signer_owns_party(
                    dkg_public_shares.signer_id,
                    *party_id,
                    &self.config.public_keys.signer_key_ids,
                ) {
                    "signer doesn't own this party"
                } else if !party_ids.insert(*party_id) {
                    "more than one commitment for a party"
                } else if !check_party_public_shares(
                    *party_id,
                    comm,
                    threshold,
                    &self.current_dkg_id.to_be_bytes(),
                ) {
                    "bad polynomial commitment"
                } else {
                    continue;
                };
                warn!(
                    signer_id = %dkg_public_shares.signer_id,
                    %party_id,
                    "DkgPublicShares rejected: {refused}"
                );
                // Fail the round rather than keep waiting for this signer. FROST has no
                // timeouts, so returning quietly here would leave the round outstanding
                // forever with only this log line to explain it.
                self.move_to(State::Idle)?;
                return Err(Error::DkgPublicSharesInvalid(dkg_public_shares.signer_id));
            }

            self.ids_to_await.remove(&dkg_public_shares.signer_id);

            self.dkg_public_shares
                .insert(dkg_public_shares.signer_id, dkg_public_shares.clone());

            debug!(
                dkg_id = %dkg_public_shares.dkg_id,
                signer_id = %dkg_public_shares.signer_id,
                "DkgPublicShares received"
            );
        }

        if self.ids_to_await.is_empty() {
            self.move_to(State::DkgPublicSharesDoneDistribute)?;
        }
        Ok(())
    }

    /// Notify signers that all public shares have been received
    pub fn send_public_shares_done(&mut self) -> Result<Packet, Error> {
        let signer_ids: Vec<u32> = self.dkg_public_shares.keys().cloned().collect();
        self.ids_to_await = signer_ids.iter().cloned().collect();
        // The accepted set is fixed from here on, so digest it once rather than once per ack.
        self.dkg_public_shares_digest =
            dkg_public_shares_digest(self.current_dkg_id, &self.dkg_public_shares);
        info!(dkg_id = %self.current_dkg_id, "Sending DkgPublicSharesDone");
        let msg = DkgPublicSharesDone {
            dkg_id: self.current_dkg_id,
            signer_ids,
        };
        let packet = Packet {
            version: WIRE_VERSION,
            sig: msg.sign(&self.config.message_private_key)?,
            msg: Message::DkgPublicSharesDone(msg),
        };
        self.move_to(State::DkgPublicSharesDoneGather)?;
        Ok(packet)
    }

    fn gather_public_shares_done_ack(&mut self, packet: &Packet) -> Result<(), Error> {
        if let Message::DkgPublicSharesDoneAck(ack) = &packet.msg {
            if ack.dkg_id != self.current_dkg_id {
                return Err(Error::BadDkgId(ack.dkg_id, self.current_dkg_id));
            }
            if !self.config.public_keys.signers.contains_key(&ack.signer_id) {
                warn!(signer_id = %ack.signer_id, "No public key in config");
                return Ok(());
            }
            if self.dkg_public_shares.contains_key(&ack.signer_id)
                && ack.public_shares_digest != self.dkg_public_shares_digest
            {
                warn!(
                    dkg_id = %ack.dkg_id,
                    signer_id = %ack.signer_id,
                    "DkgPublicSharesDoneAck public_shares_digest does not match the accepted public shares"
                );
                self.dkg_public_shares_mismatched_signer_ids
                    .insert(ack.signer_id);
            }
            self.ids_to_await.remove(&ack.signer_id);
            debug!(
                dkg_id = %ack.dkg_id,
                signer_id = %ack.signer_id,
                "DkgPublicSharesDoneAck received"
            );
        }
        if self.ids_to_await.is_empty() {
            if !self.dkg_public_shares_mismatched_signer_ids.is_empty() {
                let mut signer_ids: Vec<u32> = self
                    .dkg_public_shares_mismatched_signer_ids
                    .iter()
                    .copied()
                    .collect();
                signer_ids.sort_unstable();
                self.move_to(State::Idle)?;
                return Err(Error::DkgPublicSharesMismatch(signer_ids));
            }
            self.move_to(State::DkgPrivateDistribute)?;
        }
        Ok(())
    }

    fn gather_private_shares(&mut self, packet: &Packet) -> Result<(), Error> {
        if let Message::DkgPrivateShares(dkg_private_shares) = &packet.msg {
            if dkg_private_shares.dkg_id != self.current_dkg_id {
                return Err(Error::BadDkgId(
                    dkg_private_shares.dkg_id,
                    self.current_dkg_id,
                ));
            }

            // check that the signer_id exists in the config
            let signer_public_keys = &self.config.public_keys.signers;
            if !signer_public_keys.contains_key(&dkg_private_shares.signer_id) {
                warn!(signer_id = %dkg_private_shares.signer_id, "No public key in config");
                return Ok(());
            };

            let has_received_shares = self
                .dkg_private_shares
                .contains_key(&dkg_private_shares.signer_id);
            if has_received_shares {
                info!(signer_id = %dkg_private_shares.signer_id, "received duplicate DkgPrivateShares");
                return Ok(());
            }

            // Fail the round, as for public shares: FROST needs every signer and has no timeouts
            if let Some(refused) = private_shares_refusal::<Aggregator>(
                dkg_private_shares,
                &self.config.public_keys.signer_key_ids,
            ) {
                warn!(
                    signer_id = %dkg_private_shares.signer_id,
                    "DkgPrivateShares rejected: {refused}"
                );
                self.move_to(State::Idle)?;
                return Err(Error::DkgPrivateSharesInvalid(dkg_private_shares.signer_id));
            }

            self.ids_to_await.remove(&dkg_private_shares.signer_id);

            self.dkg_private_shares
                .insert(dkg_private_shares.signer_id, dkg_private_shares.clone());
            info!(
                dkg_id = %dkg_private_shares.dkg_id,
                signer_id = %dkg_private_shares.signer_id,
                "DkgPrivateShares received"
            );
        }

        if self.ids_to_await.is_empty() {
            self.move_to(State::DkgPrivateSharesDoneDistribute)?;
        }
        Ok(())
    }

    /// Notify signers that all private shares have been received
    pub fn send_private_shares_done(&mut self) -> Result<Packet, Error> {
        let signer_ids: Vec<u32> = self.dkg_private_shares.keys().cloned().collect();
        self.ids_to_await = signer_ids.iter().cloned().collect();
        // As for public shares, the accepted set is fixed from here on.
        self.dkg_private_shares_digest =
            dkg_private_shares_digest(self.current_dkg_id, &self.dkg_private_shares);
        info!(dkg_id = %self.current_dkg_id, "Sending DkgPrivateSharesDone");
        let msg = DkgPrivateSharesDone {
            dkg_id: self.current_dkg_id,
            signer_ids,
        };
        let packet = Packet {
            version: WIRE_VERSION,
            sig: msg.sign(&self.config.message_private_key)?,
            msg: Message::DkgPrivateSharesDone(msg),
        };
        self.move_to(State::DkgPrivateSharesDoneGather)?;
        Ok(packet)
    }

    fn gather_private_shares_done_ack(&mut self, packet: &Packet) -> Result<(), Error> {
        if let Message::DkgPrivateSharesDoneAck(ack) = &packet.msg {
            if ack.dkg_id != self.current_dkg_id {
                return Err(Error::BadDkgId(ack.dkg_id, self.current_dkg_id));
            }
            if !self.config.public_keys.signers.contains_key(&ack.signer_id) {
                warn!(signer_id = %ack.signer_id, "No public key in config");
                return Ok(());
            }
            if self.dkg_private_shares.contains_key(&ack.signer_id)
                && ack.private_shares_digest != self.dkg_private_shares_digest
            {
                warn!(
                    dkg_id = %ack.dkg_id,
                    signer_id = %ack.signer_id,
                    "DkgPrivateSharesDoneAck private_shares_digest does not match the accepted private shares"
                );
                self.dkg_private_shares_mismatched_signer_ids
                    .insert(ack.signer_id);
            }
            self.ids_to_await.remove(&ack.signer_id);
            debug!(
                dkg_id = %ack.dkg_id,
                signer_id = %ack.signer_id,
                "DkgPrivateSharesDoneAck received"
            );
        }
        if self.ids_to_await.is_empty() {
            if !self.dkg_private_shares_mismatched_signer_ids.is_empty() {
                let mut signer_ids: Vec<u32> = self
                    .dkg_private_shares_mismatched_signer_ids
                    .iter()
                    .copied()
                    .collect();
                signer_ids.sort_unstable();
                self.move_to(State::Idle)?;
                return Err(Error::DkgPrivateSharesMismatch(signer_ids));
            }
            self.move_to(State::DkgEndDistribute)?;
        }
        Ok(())
    }

    fn gather_dkg_end(&mut self, packet: &Packet) -> Result<(), Error> {
        debug!(
            dkg_id = %self.current_dkg_id,
            waiting = ?self.ids_to_await,
            "Waiting for Dkg End from signers"
        );
        if let Message::DkgEnd(dkg_end) = &packet.msg {
            if dkg_end.dkg_id != self.current_dkg_id {
                return Err(Error::BadDkgId(dkg_end.dkg_id, self.current_dkg_id));
            }
            if self.ids_to_await.contains(&dkg_end.signer_id) {
                self.ids_to_await.remove(&dkg_end.signer_id);
                self.dkg_end_messages
                    .insert(dkg_end.signer_id, dkg_end.clone());
                debug!(
                    dkg_id = %dkg_end.dkg_id,
                    signer_id = %dkg_end.signer_id,
                    waiting = ?self.ids_to_await,
                    "DkgEnd received"
                );
            }
        }

        if self.ids_to_await.is_empty() {
            let mut reported_failures = HashMap::new();

            for (signer_id, dkg_end) in &self.dkg_end_messages {
                if let DkgStatus::Failure(dkg_failure) = &dkg_end.status {
                    warn!(%signer_id, ?dkg_failure, "DkgEnd failure");
                    reported_failures.insert(*signer_id, dkg_failure.clone());
                }
            }

            if reported_failures.is_empty() {
                self.dkg_end_gathered()?;
            } else {
                return Err(Error::DkgFailure {
                    reported_failures,
                    malicious_signers: Default::default(),
                });
            }
        }
        Ok(())
    }

    fn dkg_end_gathered(&mut self) -> Result<(), Error> {
        // Build the key over exactly the DkgEndBegin signers, into locals; the key is installed
        // in one assignment at the end, so every failure below leaves the previous key untouched.
        let signer_ids = self.dkg_end_signer_ids();
        let mut party_polynomials = Vec::new();
        for signer_id in &signer_ids {
            let Some(dkg_public_shares) = self.dkg_public_shares.get(signer_id) else {
                warn!(%signer_id, "no DkgPublicShares");
                return Err(Error::BadStateChange(format!("Should not have transitioned to DkgEndGather since we were missing DkgPublicShares from signer {signer_id}")));
            };
            party_polynomials.extend(dkg_public_shares.comms.iter().cloned());
        }

        // Final check on the polynomial commitments, matching the FIRE coordinator.  The signers
        // check these on receipt, but the aggregate key is computed from the coordinator's own
        // view, so a commitment that reached only the coordinator would otherwise be summed into
        // the group key without its degree or its proof of knowledge of the constant term ever
        // being verified.
        let key = KeyState::from_dkg_round(
            &self.config,
            self.current_dkg_id,
            party_polynomials,
            signer_ids.into_iter().collect(),
        )?;

        info!(
            key = %key.aggregate_public_key,
            "Aggregate public key"
        );
        self.key = Some(key);
        // signing rounds are counted per key
        self.current_sign_id = 0;
        self.current_sign_iter_id = 0;
        self.move_to(State::Idle)
    }

    fn request_nonces(&mut self, signature_type: SignatureType) -> Result<Packet, Error> {
        self.public_nonces.clear();
        info!(
            sign_id = %self.current_sign_id,
            sign_iter_id = %self.current_sign_iter_id,
            "Requesting Nonces"
        );
        let nonce_request = NonceRequest {
            dkg_id: self.signing_key()?.dkg_id,
            sign_id: self.current_sign_id,
            sign_iter_id: self.current_sign_iter_id,
            message: self.message.clone(),
            signature_type,
        };
        let nonce_request_msg = Packet {
            version: WIRE_VERSION,
            sig: nonce_request.sign(&self.config.message_private_key)?,
            msg: Message::NonceRequest(nonce_request),
        };
        self.ids_to_await = (0..self.config.num_signers).collect();
        self.move_to(State::NonceGather(signature_type))?;
        Ok(nonce_request_msg)
    }

    fn gather_nonces(
        &mut self,
        packet: &Packet,
        signature_type: SignatureType,
    ) -> Result<(), Error> {
        if let Message::NonceResponse(nonce_response) = &packet.msg {
            let key_dkg_id = self.signing_key()?.dkg_id;
            if nonce_response.dkg_id != key_dkg_id {
                return Err(Error::BadDkgId(nonce_response.dkg_id, key_dkg_id));
            }
            if nonce_response.sign_id != self.current_sign_id {
                return Err(Error::BadSignId(
                    nonce_response.sign_id,
                    self.current_sign_id,
                ));
            }
            if nonce_response.sign_iter_id != self.current_sign_iter_id {
                return Err(Error::BadSignIterId(
                    nonce_response.sign_iter_id,
                    self.current_sign_iter_id,
                ));
            }

            // check that the signer_id exists in the config
            let signer_public_keys = &self.config.public_keys.signers;
            if !signer_public_keys.contains_key(&nonce_response.signer_id) {
                warn!(signer_id = %nonce_response.signer_id, "No public key in config");
                return Ok(());
            };

            // check that the signer is one the key was built over
            if !self
                .signing_key()?
                .signer_ids
                .contains(&nonce_response.signer_id)
            {
                warn!(signer_id = %nonce_response.signer_id, "NonceResponse rejected: signer not a participant in the key");
                return Ok(());
            }

            // check that the key_ids match the config
            let Some(signer_key_ids) = self
                .config
                .public_keys
                .signer_key_ids
                .get(&nonce_response.signer_id)
            else {
                warn!(signer_id = %nonce_response.signer_id, "No keys IDs configured");
                return Ok(());
            };

            let nonce_response_key_ids = nonce_response
                .key_ids
                .iter()
                .cloned()
                .collect::<HashSet<u32>>();
            if *signer_key_ids != nonce_response_key_ids {
                warn!(signer_id = %nonce_response.signer_id, "Nonce response key_ids didn't match config");
                return Ok(());
            }
            // A repeated key ID collapses in the set comparison above, so compare lengths too:
            // relaying it would hand signers more key IDs than nonces.
            if nonce_response_key_ids.len() != nonce_response.key_ids.len() {
                warn!(signer_id = %nonce_response.signer_id, "Nonce response key_ids contain duplicates");
                return Ok(());
            }
            // Leave a signer that sent too many or too few nonces out of the signing round: relaying
            // its response would make every signer refuse the request
            let expected =
                Aggregator::nonce_party_ids(nonce_response.signer_id, &nonce_response.key_ids)
                    .len();
            if nonce_response.nonces.len() != expected {
                warn!(
                    signer_id = %nonce_response.signer_id,
                    %expected,
                    got = %nonce_response.nonces.len(),
                    "NonceResponse rejected: wrong number of nonces"
                );
                return Ok(());
            }

            for nonce in &nonce_response.nonces {
                if !nonce.is_valid() {
                    warn!(
                        sign_id = %nonce_response.sign_id,
                        sign_iter_id = %nonce_response.sign_iter_id,
                        signer_id = %nonce_response.signer_id,
                        "Received invalid nonce in NonceResponse"
                    );
                    return Ok(());
                }
            }

            let have_nonces = self.public_nonces.contains_key(&nonce_response.signer_id);

            if have_nonces {
                info!(signer_id = %nonce_response.signer_id, "Received duplicate NonceResponse");
                return Ok(());
            }

            self.public_nonces
                .insert(nonce_response.signer_id, nonce_response.clone());
            self.ids_to_await.remove(&nonce_response.signer_id);
            debug!(
                sign_id = %nonce_response.sign_id,
                sign_iter_id = %nonce_response.sign_iter_id,
                signer_id = %nonce_response.signer_id,
                waiting = ?self.ids_to_await,
                "NonceResponse received"
            );
        }
        let recv_key_ids = self
            .public_nonces
            .values()
            .flat_map(|nr| nr.key_ids.iter().copied())
            .collect::<HashSet<u32>>();
        if recv_key_ids.len() >= self.config.sign_threshold as usize {
            let aggregate_nonce = self.compute_aggregate_nonce()?;
            info!(
                %aggregate_nonce,
                "Aggregate nonce"
            );

            // Lock in the set of signers that will participate in the signing round.
            self.ids_to_await = self.public_nonces.keys().copied().collect();
            self.move_to(State::SigShareRequest(signature_type))?;
        }
        Ok(())
    }

    fn request_sig_shares(&mut self, signature_type: SignatureType) -> Result<Packet, Error> {
        self.signature_shares.clear();
        info!(
            sign_id = %self.current_sign_id,
            "Requesting Signature Shares"
        );
        let nonce_responses = self
            .public_nonces
            .values()
            .cloned()
            .collect::<Vec<NonceResponse>>();
        let sig_share_request = SignatureShareRequest {
            dkg_id: self.signing_key()?.dkg_id,
            sign_id: self.current_sign_id,
            sign_iter_id: self.current_sign_iter_id,
            nonce_responses,
            message: self.message.clone(),
            signature_type,
        };
        let sig_share_request_msg = Packet {
            version: WIRE_VERSION,
            sig: sig_share_request.sign(&self.config.message_private_key)?,
            msg: Message::SignatureShareRequest(sig_share_request),
        };
        self.ids_to_await = self.public_nonces.keys().copied().collect();
        self.move_to(State::SigShareGather(signature_type))?;

        Ok(sig_share_request_msg)
    }

    fn gather_sig_shares(
        &mut self,
        packet: &Packet,
        signature_type: SignatureType,
    ) -> Result<(), Error> {
        if let Message::SignatureShareResponse(sig_share_response) = &packet.msg {
            let key_dkg_id = self.signing_key()?.dkg_id;
            // A late share must not take the place of the signer's real one, nor end the round
            if (
                sig_share_response.dkg_id,
                sig_share_response.sign_id,
                sig_share_response.sign_iter_id,
            ) != (key_dkg_id, self.current_sign_id, self.current_sign_iter_id)
            {
                warn!(
                    signer_id = %sig_share_response.signer_id,
                    dkg_id = %sig_share_response.dkg_id,
                    sign_id = %sig_share_response.sign_id,
                    sign_iter_id = %sig_share_response.sign_iter_id,
                    "SignatureShareResponse ignored: not for the current signing round"
                );
                return Ok(());
            }

            // check that the signer_id exists in the config
            let signer_public_keys = &self.config.public_keys.signers;
            if !signer_public_keys.contains_key(&sig_share_response.signer_id) {
                warn!(signer_id = %sig_share_response.signer_id, "No public key in config");
                return Ok(());
            };

            // check that the signer is one the key was built over
            if !self
                .signing_key()?
                .signer_ids
                .contains(&sig_share_response.signer_id)
            {
                warn!(signer_id = %sig_share_response.signer_id, "SignatureShareResponse rejected: signer not a participant in the key");
                return Ok(());
            }

            // check that the key_ids match the config
            let Some(signer_key_ids) = self
                .config
                .public_keys
                .signer_key_ids
                .get(&sig_share_response.signer_id)
            else {
                warn!(signer_id = %sig_share_response.signer_id, "No keys IDs configured");
                return Ok(());
            };

            let mut sig_share_response_key_ids = HashSet::new();
            for sig_share in &sig_share_response.signature_shares {
                for key_id in &sig_share.key_ids {
                    sig_share_response_key_ids.insert(*key_id);
                }
            }

            if *signer_key_ids != sig_share_response_key_ids {
                warn!(signer_id = %sig_share_response.signer_id, "SignatureShareResponse key_ids didn't match config");
                return Ok(());
            }

            let nonce_response = self.public_nonces.get(&sig_share_response.signer_id);
            if !shares_are_for_nonces::<Aggregator>(nonce_response, sig_share_response) {
                warn!(signer_id = %sig_share_response.signer_id, "SignatureShareResponse shares are not for the signer's parties");
                return Ok(());
            }

            let have_shares = self
                .signature_shares
                .contains_key(&sig_share_response.signer_id);

            if have_shares {
                info!(signer_id = %sig_share_response.signer_id, "received duplicate SignatureShareResponse");
                return Ok(());
            }

            self.signature_shares.insert(
                sig_share_response.signer_id,
                sig_share_response.signature_shares.clone(),
            );
            self.ids_to_await.remove(&sig_share_response.signer_id);
            debug!(
                sign_id = %sig_share_response.sign_id,
                signer_id = %sig_share_response.signer_id,
                waiting = ?self.ids_to_await,
                "SignatureShareResponse received"
            );
        }
        if self.ids_to_await.is_empty() {
            // Calculate the aggregate signature using the signers that participated.
            let nonce_responses = self
                .public_nonces
                .values()
                .cloned()
                .collect::<Vec<NonceResponse>>();

            let nonces = nonce_responses
                .iter()
                .flat_map(|nr| nr.nonces.clone())
                .collect::<Vec<PublicNonce>>();

            let key_ids = nonce_responses
                .iter()
                .flat_map(|nr| nr.key_ids.clone())
                .collect::<Vec<u32>>();

            let shares = &self
                .public_nonces
                .keys()
                .flat_map(|i| {
                    if let Some(shares) = self.signature_shares.get(i) {
                        shares.clone()
                    } else {
                        warn!(sign_id = %self.current_sign_id, signer_id = %i, "Have nonces but no signature shares from signer");
                        vec![]
                    }
                })
                .collect::<Vec<SignatureShare>>();

            debug!(
                nonces_len = %nonces.len(),
                shares_len = %shares.len(),
                "aggregator.sign"
            );

            let party_polynomials = self.signing_key()?.party_polynomials.clone();
            self.aggregator.init(&party_polynomials)?;

            if let SignatureType::Taproot(merkle_root) = signature_type {
                let schnorr_proof = self.aggregator.sign_taproot(
                    &self.message,
                    &nonces,
                    shares,
                    &key_ids,
                    merkle_root,
                )?;
                debug!(
                    r = %schnorr_proof.r,
                    s = %schnorr_proof.s,
                    "SchnorrProof"
                );
                self.schnorr_proof = Some(schnorr_proof);
            } else if let SignatureType::Schnorr = signature_type {
                let schnorr_proof =
                    self.aggregator
                        .sign_schnorr(&self.message, &nonces, shares, &key_ids)?;
                debug!(
                    r = %schnorr_proof.r,
                    s = %schnorr_proof.s,
                    "SchnorrProof"
                );
                self.schnorr_proof = Some(schnorr_proof);
            } else {
                let signature = self
                    .aggregator
                    .sign(&self.message, &nonces, shares, &key_ids)?;
                debug!(
                    R = %signature.R,
                    z = %signature.z,
                    "Signature"
                );
                self.signature = Some(signature);
            }

            self.move_to(State::Idle)?;
        }
        Ok(())
    }

    #[allow(non_snake_case)]
    fn compute_aggregate_nonce(&self) -> Result<Point, Error> {
        let party_ids = self
            .public_nonces
            .values()
            .flat_map(|pn| Aggregator::nonce_party_ids(pn.signer_id, &pn.key_ids))
            .collect::<Vec<u32>>();
        let nonces = self
            .public_nonces
            .values()
            .flat_map(|pn| pn.nonces.clone())
            .collect::<Vec<PublicNonce>>();
        let group_key = self.signing_key()?.aggregate_public_key;
        let (_, aggregate_nonce) =
            compute::intermediate(&self.message, group_key, &party_ids, &nonces)?;

        Ok(aggregate_nonce)
    }
}

impl<Aggregator: AggregatorTrait> StateMachine<State, Error> for Coordinator<Aggregator> {
    fn move_to(&mut self, state: State) -> Result<(), Error> {
        self.can_move_to(&state)?;
        self.state = state;
        Ok(())
    }

    fn can_move_to(&self, state: &State) -> Result<(), Error> {
        let prev_state = &self.state;
        let accepted = match state {
            State::Idle => true,
            State::DkgPublicDistribute => prev_state == &State::Idle,
            State::DkgPublicGather => {
                prev_state == &State::DkgPublicDistribute || prev_state == &State::DkgPublicGather
            }
            State::DkgPublicSharesDoneDistribute => prev_state == &State::DkgPublicGather,
            State::DkgPublicSharesDoneGather => {
                prev_state == &State::DkgPublicSharesDoneDistribute
                    || prev_state == &State::DkgPublicSharesDoneGather
            }
            State::DkgPrivateDistribute => prev_state == &State::DkgPublicSharesDoneGather,
            State::DkgPrivateGather => {
                prev_state == &State::DkgPrivateDistribute || prev_state == &State::DkgPrivateGather
            }
            State::DkgPrivateSharesDoneDistribute => prev_state == &State::DkgPrivateGather,
            State::DkgPrivateSharesDoneGather => {
                prev_state == &State::DkgPrivateSharesDoneDistribute
                    || prev_state == &State::DkgPrivateSharesDoneGather
            }
            State::DkgEndDistribute => prev_state == &State::DkgPrivateSharesDoneGather,
            State::DkgEndGather => prev_state == &State::DkgEndDistribute,
            State::NonceRequest(_) => {
                prev_state == &State::Idle || prev_state == &State::DkgEndGather
            }
            State::NonceGather(signature_type) => {
                prev_state == &State::NonceRequest(*signature_type)
                    || prev_state == &State::NonceGather(*signature_type)
            }
            State::SigShareRequest(signature_type) => {
                prev_state == &State::NonceGather(*signature_type)
            }
            State::SigShareGather(signature_type) => {
                prev_state == &State::SigShareRequest(*signature_type)
                    || prev_state == &State::SigShareGather(*signature_type)
            }
        };
        if accepted {
            debug!("state change from {prev_state:?} to {state:?}");
            Ok(())
        } else {
            Err(Error::BadStateChange(format!(
                "{prev_state:?} to {state:?}"
            )))
        }
    }
}

impl<Aggregator: AggregatorTrait> CoordinatorTrait for Coordinator<Aggregator> {
    /// Create a new coordinator
    fn new(config: Config) -> Self {
        Self {
            aggregator: Aggregator::new(config.num_keys, config.threshold),
            config,
            current_dkg_id: 0,
            current_sign_id: 0,
            current_sign_iter_id: 0,
            dkg_public_shares: Default::default(),
            dkg_public_shares_mismatched_signer_ids: Default::default(),
            dkg_public_shares_digest: Default::default(),
            dkg_private_shares: Default::default(),
            dkg_private_shares_digest: Default::default(),
            dkg_private_shares_mismatched_signer_ids: Default::default(),
            dkg_end_messages: Default::default(),
            key: None,
            public_nonces: Default::default(),
            signature_shares: Default::default(),
            signature: None,
            schnorr_proof: None,
            message: Default::default(),
            ids_to_await: Default::default(),
            state: State::Idle,
            coordinator_public_key: None,
        }
    }

    fn load(state: &SavedState) -> Self {
        Self {
            aggregator: Aggregator::new(state.config.num_keys, state.config.threshold),
            config: state.config.clone(),
            current_dkg_id: state.current_dkg_id,
            current_sign_id: state.current_sign_id,
            current_sign_iter_id: state.current_sign_iter_id,
            dkg_public_shares: state.dkg_public_shares.clone(),
            dkg_public_shares_mismatched_signer_ids: state
                .dkg_public_shares_mismatched_signer_ids
                .clone(),
            dkg_public_shares_digest: state.dkg_public_shares_digest,
            dkg_private_shares: state.dkg_private_shares.clone(),
            dkg_private_shares_digest: state.dkg_private_shares_digest,
            dkg_private_shares_mismatched_signer_ids: state
                .dkg_private_shares_mismatched_signer_ids
                .clone(),
            dkg_end_messages: state.dkg_end_messages.clone(),
            key: state.key.clone(),
            public_nonces: state
                .message_nonces
                .get(&Vec::new())
                .map(|info| info.public_nonces.clone())
                .unwrap_or_default(),
            signature_shares: state.signature_shares.clone(),
            signature: state.signature.clone(),
            schnorr_proof: state.schnorr_proof.clone(),
            message: state.message.clone(),
            ids_to_await: state.dkg_wait_signer_ids.clone(),
            state: state.state.clone(),
            coordinator_public_key: state.coordinator_public_key,
        }
    }

    fn save(&self) -> SavedState {
        let round_info = SignRoundInfo {
            public_nonces: self.public_nonces.clone(),
            nonce_recv_key_ids: Default::default(),
            sign_recv_key_ids: Default::default(),
            sign_wait_signer_ids: Default::default(),
        };
        let mut message_nonces = BTreeMap::new();

        message_nonces.insert(Vec::new(), round_info);

        SavedState {
            config: self.config.clone(),
            current_dkg_id: self.current_dkg_id,
            current_sign_id: self.current_sign_id,
            current_sign_iter_id: self.current_sign_iter_id,
            dkg_public_shares: self.dkg_public_shares.clone(),
            dkg_public_shares_mismatched_signer_ids: self
                .dkg_public_shares_mismatched_signer_ids
                .clone(),
            dkg_public_shares_digest: self.dkg_public_shares_digest,
            dkg_private_shares: self.dkg_private_shares.clone(),
            dkg_private_shares_digest: self.dkg_private_shares_digest,
            dkg_private_shares_mismatched_signer_ids: self
                .dkg_private_shares_mismatched_signer_ids
                .clone(),
            dkg_end_messages: self.dkg_end_messages.clone(),
            key: self.key.clone(),
            message_nonces,
            signature_shares: self.signature_shares.clone(),
            signature: self.signature.clone(),
            schnorr_proof: self.schnorr_proof.clone(),
            message: self.message.clone(),
            dkg_wait_signer_ids: self.ids_to_await.clone(),
            state: self.state.clone(),
            dkg_public_start: Default::default(),
            dkg_private_start: Default::default(),
            dkg_end_start: Default::default(),
            nonce_start: Default::default(),
            sign_start: Default::default(),
            malicious_signer_ids: Default::default(),
            malicious_dkg_signer_ids: Default::default(),
            coordinator_public_key: self.coordinator_public_key,
        }
    }

    /// Retrieve the config
    fn get_config(&self) -> Config {
        self.config.clone()
    }

    fn set_coordinator_public_key(&mut self, key: Option<ecdsa::PublicKey>) {
        self.coordinator_public_key = key;
    }

    fn process(
        &mut self,
        packet: &Packet,
    ) -> Result<(Option<Packet>, Option<OperationResult>), Error> {
        self.process_message(packet)
    }

    /// Retrieve the aggregate public key
    fn get_aggregate_public_key(&self) -> Option<Point> {
        self.key.as_ref().map(|key| key.aggregate_public_key)
    }

    fn get_key(&self) -> Option<&KeyState> {
        self.key.as_ref()
    }

    /// Retrieve the current message bytes being signed
    fn get_message(&self) -> Vec<u8> {
        self.message.clone()
    }

    /// Retrive the current state
    fn get_state(&self) -> State {
        self.state.clone()
    }

    /// Start a DKG round
    fn start_dkg_round(&mut self, dkg_id: Option<u64>) -> Result<Packet, Error> {
        let dkg_id = match dkg_id {
            Some(id) => id,
            None => self
                .highest_dkg_id()
                .checked_add(1)
                .ok_or(Error::DkgIdOverflow)?,
        };
        // Round ids only go up, past both the last round and the held key's round
        if dkg_id <= self.highest_dkg_id() {
            return Err(Error::StaleDkgId(dkg_id, self.highest_dkg_id()));
        }
        self.can_move_to(&State::DkgPublicDistribute)?;
        self.current_dkg_id = dkg_id;
        info!("Starting DKG round {}", self.current_dkg_id);
        self.move_to(State::DkgPublicDistribute)?;
        self.start_public_shares()
    }

    /// Start a signing round
    fn start_signing_round(
        &mut self,
        message: &[u8],
        signature_type: SignatureType,
        sign_id: Option<u64>,
    ) -> Result<Packet, Error> {
        // We cannot sign if we haven't first set DKG (either manually or via DKG round).
        self.signing_key()?;
        let sign_id = match sign_id {
            Some(id) => id,
            None => self
                .current_sign_id
                .checked_add(1)
                .ok_or(Error::SignIdOverflow)?,
        };
        // Signing rounds under a key only go up; signers would ignore any other
        if sign_id <= self.current_sign_id {
            return Err(Error::StaleSignId(sign_id, self.current_sign_id));
        }
        let round = SignRound {
            sign_id,
            sign_iter_id: 0,
        };
        self.begin_signing_round(message, signature_type, round)
    }

    // Reset round state; the key is kept
    fn reset(&mut self) {
        self.state = State::Idle;
        self.clear_dkg_round();
        self.public_nonces.clear();
        self.signature_shares.clear();
        self.ids_to_await = (0..self.config.num_signers).collect();
    }
}

#[cfg(test)]
/// Test module for coordinator functionality
pub mod test {
    use super::*;
    use crate::{common::PolyCommitment, errors::AggregatorError};

    #[test]
    #[cfg(feature = "with_v1")]
    fn held_key_survives_a_malformed_rekey_v1() {
        for held in [HeldKey::RanTheRound, HeldKey::RestoredWithKey] {
            crate::state_machine::coordinator::test::held_key_survives_a_malformed_rekey::<
                FrostCoordinator<v1::Aggregator>,
                v1::Signer,
            >(held);
        }
    }

    #[test]
    fn held_key_survives_a_malformed_rekey_v2() {
        for held in [HeldKey::RanTheRound, HeldKey::RestoredWithKey] {
            crate::state_machine::coordinator::test::held_key_survives_a_malformed_rekey::<
                FrostCoordinator<v2::Aggregator>,
                v2::Signer,
            >(held);
        }
    }

    /// A single malicious signer, broadcasting the same malformed commitment to everyone, must
    /// not be able to crash the coordinator at the next signing round.
    ///
    /// Note this is NOT the `empty_public_shares` case: that sends `comms: vec![]`, so the
    /// receipt-time insertion loop iterates zero times and nothing is cached. The poison needs a
    /// commitment that is present but whose `poly` is empty, which `gather_public_shares` stores
    /// before anything validates it. No equivocation is involved; every signer sees the same
    /// malformed message and correctly fails the round.
    fn malformed_public_shares_do_not_poison_the_next_signing_round<
        Aggregator: AggregatorTrait,
        SignerType: SignerTrait,
    >() {
        // A completed round first, so `aggregate_public_key` is Some and signing is permitted.
        let (mut coordinators, mut signers) =
            run_dkg::<FrostCoordinator<Aggregator>, SignerType>(5, 2);
        assert!(coordinators[0].get_aggregate_public_key().is_some());

        // A second round in which signer 0 empties the polynomial inside its commitment.
        let message = coordinators[0].start_dkg_round(None).unwrap();
        let (outbound, results) = feedback_mutated_messages(
            &mut coordinators,
            &mut signers,
            &[message],
            |signer, packets| {
                if signer.signer_id != 0 {
                    return packets.clone();
                }
                packets
                    .iter()
                    .map(|packet| {
                        let Message::DkgPublicShares(shares) = &packet.msg else {
                            return packet.clone();
                        };
                        let mut shares = shares.clone();
                        for comm in shares.comms.iter_mut() {
                            comm.1.poly.clear();
                        }
                        Packet {
                            version: WIRE_VERSION,
                            sig: packet.sig.clone(),
                            msg: Message::DkgPublicShares(shares),
                        }
                    })
                    .collect()
            },
        );

        // The refusal is reported, naming the sender, rather than leaving the round waiting on
        // signer 0 with only a log line. Before #251 this list was empty and FROST, which has no
        // timeouts, sat in DkgPublicGather indefinitely.
        assert!(
            results.iter().any(|r| matches!(
                r,
                OperationResult::DkgError(DkgError::DkgPublicSharesInvalid(0))
            )),
            "the refusal must be reported against signer 0; got {results:?}"
        );
        assert_eq!(
            coordinators[0].get_state(),
            State::Idle,
            "a refused round must not be left in flight"
        );

        // Drive the round to quiescence; the failure surfaces several message rounds later.
        let mut pending = outbound;
        for _ in 0..12 {
            if pending.is_empty() {
                break;
            }
            let (next, _) = feedback_messages(&mut coordinators, &mut signers, &pending);
            pending = next;
        }

        // The malformed message is refused at receipt, so nothing it carried is cached, and the
        // key's commitments are still the previous round's. Before the receipt-time check, the
        // coordinator held an empty-poly commitment here, and a round that later reached share
        // aggregation would index it and panic.
        assert!(
            coordinators[0]
                .get_key()
                .expect("the previous round's key is kept")
                .party_polynomials
                .values()
                .all(|comm| comm.poly.len() == coordinators[0].config.threshold as usize),
            "a malformed commitment must never be cached"
        );
        assert!(
            !coordinators[0].dkg_public_shares.contains_key(&0),
            "a malformed DkgPublicShares message must not be stored"
        );

        // And signing under the previous key goes on
        run_sign(
            &mut coordinators,
            &mut signers,
            b"msg",
            SignatureType::Frost,
        );
    }

    #[test]
    fn malformed_public_shares_do_not_poison_the_next_signing_round_v2() {
        malformed_public_shares_do_not_poison_the_next_signing_round::<v2::Aggregator, v2::Signer>(
        );
    }

    /// The aggregate key is summed from the coordinator's own view of the public shares, so a
    /// commitment that reached only the coordinator must still be rejected.
    ///
    /// Driven directly rather than through `feedback_mutated_messages`, deliberately: a bad
    /// commitment broadcast to the signers is caught by *their* `check_public_shares` and the
    /// round fails before this point, which exercises a different check. The gap this covers is
    /// the coordinator-only view, which an end-to-end mutation cannot express.
    fn dkg_end_gathered_rejects_bad_public_shares<
        Aggregator: AggregatorTrait,
        SignerType: SignerTrait,
    >() {
        let (mut coordinators, _) = run_dkg::<FrostCoordinator<Aggregator>, SignerType>(5, 2);
        let coordinator = coordinators.first_mut().unwrap();

        // The honest view must pass, or the assertion below proves nothing.
        coordinator
            .dkg_end_gathered()
            .expect("honest public shares must be accepted");

        let (victim_signer_id, victim_party_id) = {
            let (signer_id, shares) = coordinator.dkg_public_shares.iter().next().unwrap();
            (*signer_id, shares.comms.first().unwrap().0)
        };
        let honest_comm = coordinator.dkg_public_shares[&victim_signer_id].comms[0]
            .1
            .clone();

        let assert_named = |err: Error, case: &str| match err {
            Error::Aggregator(AggregatorError::BadPolyCommitments(ids)) => assert_eq!(
                ids,
                vec![compute::id(victim_party_id)],
                "{case}: the rejection must name the offending party"
            ),
            other => panic!("{case}: expected BadPolyCommitments, got {other:?}"),
        };

        // Every part of the check matters on this path, so pin each one.

        // The proof of knowledge: a substituted constant term is what a rogue key contribution
        // looks like, and the proof no longer matches poly[0].
        coordinator
            .dkg_public_shares
            .get_mut(&victim_signer_id)
            .unwrap()
            .comms[0]
            .1
            .poly[0] = Point::from(Scalar::from(0xbadu32));
        assert_named(
            coordinator
                .dkg_end_gathered()
                .expect_err("a tampered constant term must be rejected"),
            "tampered constant term",
        );

        // The degree: a commitment short of `threshold` coefficients would otherwise reach
        // `aggregator.init` at the first signing round, which indexes poly[i] for i < threshold
        // without a length check, and panic the coordinator.
        {
            let comms = &mut coordinator
                .dkg_public_shares
                .get_mut(&victim_signer_id)
                .unwrap()
                .comms;
            comms[0].1 = honest_comm.clone();
            comms[0].1.poly.pop();
        }
        assert_named(
            coordinator
                .dkg_end_gathered()
                .expect_err("a commitment short of threshold coefficients must be rejected"),
            "short commitment",
        );

        // The party: another party's commitment is valid in itself, but not for this party.
        let other_comm = coordinator
            .dkg_public_shares
            .iter()
            .find(|(signer_id, _)| **signer_id != victim_signer_id)
            .map(|(_, shares)| shares.comms[0].1.clone())
            .unwrap();
        coordinator
            .dkg_public_shares
            .get_mut(&victim_signer_id)
            .unwrap()
            .comms[0]
            .1 = other_comm;
        assert_named(
            coordinator
                .dkg_end_gathered()
                .expect_err("another party's commitment must be rejected"),
            "copied commitment",
        );
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn dkg_end_gathered_rejects_bad_public_shares_v1() {
        dkg_end_gathered_rejects_bad_public_shares::<v1::Aggregator, v1::Signer>();
    }

    #[test]
    fn dkg_end_gathered_rejects_bad_public_shares_v2() {
        dkg_end_gathered_rejects_bad_public_shares::<v2::Aggregator, v2::Signer>();
    }

    /// The coordinator refused signer 1's `DkgPublicShares` and ended the round, naming signer 1.
    fn refused_and_failed<Aggregator: AggregatorTrait>(
        (coordinator, results): (FrostCoordinator<Aggregator>, Vec<OperationResult>),
    ) {
        assert!(
            matches!(
                results[..],
                [OperationResult::DkgError(DkgError::DkgPublicSharesInvalid(
                    1
                ))]
            ),
            "{results:?}"
        );
        assert_eq!(coordinator.get_state(), State::Idle);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn public_shares_naming_a_party_twice_v1() {
        refused_and_failed(
            crate::state_machine::coordinator::test::public_shares_naming_a_party_twice::<
                FrostCoordinator<v1::Aggregator>,
                v1::Signer,
            >(),
        );
    }

    #[test]
    fn public_shares_naming_a_party_twice_v2() {
        refused_and_failed(
            crate::state_machine::coordinator::test::public_shares_naming_a_party_twice::<
                FrostCoordinator<v2::Aggregator>,
                v2::Signer,
            >(),
        );
    }

    /// A proof of knowledge copied from another party is refused at receipt, and the round fails
    /// naming its sender
    fn copied_proof_of_knowledge<Aggregator: AggregatorTrait, SignerType: SignerTrait>() {
        let (coordinator, results) =
            crate::state_machine::coordinator::test::run_dkg_with_copied_proof::<
                FrostCoordinator<Aggregator>,
                SignerType,
            >();
        assert!(
            matches!(
                results[..],
                [OperationResult::DkgError(DkgError::DkgPublicSharesInvalid(
                    1
                ))]
            ),
            "{results:?}"
        );
        assert_eq!(coordinator.state, State::Idle);
        assert!(!coordinator.dkg_public_shares.contains_key(&1));
        assert!(coordinator.get_aggregate_public_key().is_none());
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn copied_proof_of_knowledge_v1() {
        copied_proof_of_knowledge::<v1::Aggregator, v1::Signer>();
    }

    #[test]
    fn copied_proof_of_knowledge_v2() {
        copied_proof_of_knowledge::<v2::Aggregator, v2::Signer>();
    }

    /// A second `DkgPublicShares` from a signer whose first was accepted is ignored, whatever it
    /// holds.  As a first message it would be refused and end the round.  As a second it must
    /// not, or a signer could end a round after the coordinator has accepted it.
    fn second_public_shares_cannot_end_the_round<
        Aggregator: AggregatorTrait,
        SignerType: SignerTrait,
    >() {
        let (mut coordinators, mut signers) =
            setup::<FrostCoordinator<Aggregator>, SignerType>(5, 2);
        let mut coordinator = coordinators.remove(0);
        let mut rng = OsRng;

        let begin = coordinator.start_dkg_round(None).unwrap();
        let mut packets = vec![];
        for signer in signers.iter_mut().take(2) {
            packets.extend(
                signer
                    .process_inbound_messages(std::slice::from_ref(&begin), &mut rng)
                    .unwrap(),
            );
        }
        let Message::DkgPublicShares(ref victim) = packets[0].msg else {
            panic!("expected DkgPublicShares, got {:?}", packets[0].msg);
        };
        assert_eq!(victim.signer_id, 0);
        let victim_party = victim.comms[0].0;

        // Signer 1's honest message is accepted
        let first = packets[1].clone();
        let (outbound, result) = coordinator.process(&first).unwrap();
        assert!(outbound.is_none());
        assert!(result.is_none());
        let accepted = coordinator.dkg_public_shares[&1].comms.len();

        // A second message from signer 1 that names a party twice
        let mut repeats = first.clone();
        let Message::DkgPublicShares(ref mut shares) = repeats.msg else {
            panic!("expected DkgPublicShares, got {:?}", repeats.msg);
        };
        assert_eq!(shares.signer_id, 1);
        let repeated = shares.comms[0].clone();
        shares.comms.push(repeated);

        // And one with a commitment for a party of signer 0
        let mut foreign = first.clone();
        let Message::DkgPublicShares(ref mut shares) = foreign.msg else {
            panic!("expected DkgPublicShares, got {:?}", foreign.msg);
        };
        let comm = shares.comms[0].1.clone();
        shares.comms.push((victim_party, comm));

        for second in [repeats, foreign] {
            let (outbound, result) = coordinator.process(&second).unwrap();
            assert!(outbound.is_none());
            assert!(result.is_none(), "{result:?}");
            assert_eq!(coordinator.state, State::DkgPublicGather);
            assert_eq!(coordinator.dkg_public_shares[&1].comms.len(), accepted);
            assert_eq!(coordinator.dkg_public_shares.len(), 1);
        }
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn second_public_shares_cannot_end_the_round_v1() {
        second_public_shares_cannot_end_the_round::<v1::Aggregator, v1::Signer>();
    }

    #[test]
    fn second_public_shares_cannot_end_the_round_v2() {
        second_public_shares_cannot_end_the_round::<v2::Aggregator, v2::Signer>();
    }

    #[cfg(feature = "with_v1")]
    use crate::v1;
    use crate::{
        curve::scalar::Scalar,
        net::{
            DkgBegin, Message, NonceRequest, Packet, SignatureShareResponse, SignatureType,
            WIRE_VERSION,
        },
        schnorr::{self, ID},
        state_machine::{
            coordinator::{
                frost::Coordinator as FrostCoordinator,
                test::{
                    another_version_is_refused, bad_message_private_key,
                    bad_signature_share_request, btc_sign_verify, check_signature_shares,
                    coordinator_state_machine, empty_private_shares, empty_public_shares,
                    end_begin_digest_mismatch, equal_after_save_load, equivocating_private_shares,
                    equivocating_public_shares, feedback_messages, feedback_mutated_messages,
                    invalid_nonce, new_coordinator, private_begin_digest_mismatch, run_dkg,
                    run_dkg_sign, run_sign, setup, sign_request_with_wrong_key_ids,
                    start_dkg_round, start_signing_round, verify_packet_sigs, HeldKey,
                },
                Config, Coordinator as CoordinatorTrait, State,
            },
            OperationResult,
        },
        traits::{Aggregator as AggregatorTrait, Signer as SignerTrait},
        v2,
    };
    use rand_core::OsRng;

    #[test]
    #[cfg(feature = "with_v1")]
    fn repeated_dkg_v1() {
        crate::state_machine::coordinator::test::repeated_dkg::<
            FrostCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn repeated_dkg_v2() {
        crate::state_machine::coordinator::test::repeated_dkg::<
            FrostCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn new_coordinator_v1() {
        new_coordinator::<FrostCoordinator<v1::Aggregator>>();
    }

    #[test]
    fn new_coordinator_v2() {
        new_coordinator::<FrostCoordinator<v2::Aggregator>>();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn equal_after_save_load_v1() {
        equal_after_save_load::<FrostCoordinator<v1::Aggregator>, v1::Signer>(2, 2);
    }

    #[test]
    fn equal_after_save_load_v2() {
        equal_after_save_load::<FrostCoordinator<v2::Aggregator>, v2::Signer>(2, 2);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn coordinator_state_machine_v1() {
        coordinator_state_machine::<FrostCoordinator<v1::Aggregator>>();
    }

    #[test]
    fn coordinator_state_machine_v2() {
        coordinator_state_machine::<FrostCoordinator<v2::Aggregator>>();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn start_dkg_round_v1() {
        start_dkg_round::<FrostCoordinator<v1::Aggregator>>(None);
        start_dkg_round::<FrostCoordinator<v1::Aggregator>>(Some(12345u64));
    }

    #[test]
    fn start_dkg_round_v2() {
        start_dkg_round::<FrostCoordinator<v2::Aggregator>>(None);
        start_dkg_round::<FrostCoordinator<v2::Aggregator>>(Some(12345u64));
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn installed_key_signs_v1() {
        crate::state_machine::coordinator::test::installed_key_signs::<
            FrostCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn installed_key_signs_v2() {
        crate::state_machine::coordinator::test::installed_key_signs::<
            FrostCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn installed_polynomials_are_checked_v1() {
        crate::state_machine::coordinator::test::installed_polynomials_are_checked::<
            FrostCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn installed_polynomials_are_checked_v2() {
        crate::state_machine::coordinator::test::installed_polynomials_are_checked::<
            FrostCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn start_signing_round_v1() {
        start_signing_round::<FrostCoordinator<v1::Aggregator>>(None);
        start_signing_round::<FrostCoordinator<v1::Aggregator>>(Some(12345u64));
    }

    #[test]
    fn start_signing_round_v2() {
        start_signing_round::<FrostCoordinator<v2::Aggregator>>(None);
        start_signing_round::<FrostCoordinator<v2::Aggregator>>(Some(12345u64));
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn start_public_shares_v1() {
        start_public_shares::<v1::Aggregator>();
    }

    #[test]
    fn start_public_shares_v2() {
        start_public_shares::<v2::Aggregator>();
    }

    fn start_public_shares<Aggregator: AggregatorTrait>() {
        let mut rng = OsRng;
        let config = Config::new(10, 40, 28, Scalar::random(&mut rng));
        let mut coordinator = FrostCoordinator::<Aggregator>::new(config);

        coordinator.state = State::DkgPublicDistribute; // Must be in this state before calling start public shares

        let result = coordinator.start_public_shares().unwrap();

        assert!(matches!(result.msg, Message::DkgBegin(_)));
        assert_eq!(coordinator.get_state(), State::DkgPublicGather);
        assert_eq!(coordinator.current_dkg_id, 0);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn start_private_shares_v1() {
        start_private_shares::<v1::Aggregator>();
    }

    #[test]
    fn start_private_shares_v2() {
        start_private_shares::<v2::Aggregator>();
    }

    fn start_private_shares<Aggregator: AggregatorTrait>() {
        let mut rng = OsRng;
        let config = Config::new(10, 40, 28, Scalar::random(&mut rng));
        let mut coordinator = FrostCoordinator::<Aggregator>::new(config);

        coordinator.state = State::DkgPrivateDistribute; // Must be in this state before calling start private shares

        let message = coordinator.start_private_shares().unwrap();
        assert!(matches!(message.msg, Message::DkgPrivateBegin(_)));
        assert_eq!(coordinator.get_state(), State::DkgPrivateGather);
        assert_eq!(coordinator.current_dkg_id, 0);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn dkg_public_share_v1() {
        dkg_public_share::<v1::Aggregator, v1::Signer>();
    }

    #[test]
    fn dkg_public_share_v2() {
        dkg_public_share::<v2::Aggregator, v2::Signer>();
    }

    /// test basic insertion and detection of duplicates for DkgPublicShares
    fn dkg_public_share<Aggregator: AggregatorTrait, Signer: SignerTrait>() {
        let ctx = 0u64.to_be_bytes();
        let mut rng = OsRng;
        let (coordinators, _) = setup::<FrostCoordinator<Aggregator>, Signer>(2, 1);
        let mut coordinator: FrostCoordinator<Aggregator> = coordinators[0].clone();
        // The commitments below are for party 0.  In v1 a party is a key, so signer 0 must own it.
        coordinator
            .config
            .public_keys
            .signer_key_ids
            .insert(0, HashSet::from([0]));

        coordinator.start_dkg_round(None).unwrap(); // = State::DkgPublicGather;

        // A well-formed one is gathered. The proof of knowledge is over poly[0], so the
        // commitment has to be built around a secret we hold.
        let threshold = coordinator.config.threshold as usize;
        let secret = Scalar::random(&mut rng);
        let mut poly = vec![Point::from(secret)];
        while poly.len() < threshold {
            poly.push(Point::from(Scalar::random(&mut rng)));
        }
        let comms = vec![(
            0,
            PolyCommitment {
                id: ID::new(
                    &Scalar::from(0u32),
                    &secret,
                    &coordinator.current_dkg_id.to_be_bytes(),
                    &mut rng,
                ),
                poly,
            },
        )];
        let kex_private_key = Scalar::random(&mut rng);
        let kex_proof = DkgPublicShares::kex_prove(1, 0, &comms, &kex_private_key, &mut rng);
        let public_shares = DkgPublicShares {
            dkg_id: 1,
            signer_id: 0,
            comms,
            kex_public_key: Point::from(kex_private_key),
            kex_proof,
        };
        let packet = Packet {
            version: WIRE_VERSION,
            msg: Message::DkgPublicShares(public_shares.clone()),
            sig: Default::default(),
        };
        coordinator.gather_public_shares(&packet).unwrap();
        assert_eq!(1, coordinator.dkg_public_shares.len());

        // check that a duplicate public share is ignored
        let dup_public_shares = DkgPublicShares {
            dkg_id: 1,
            signer_id: 0,
            comms: vec![(
                0,
                PolyCommitment {
                    id: ID::new(&Scalar::new(), &Scalar::new(), &ctx, &mut rng),
                    poly: vec![],
                },
            )],
            kex_public_key: Point::from(Scalar::random(&mut rng)),
            kex_proof: schnorr::Proof {
                R: Point::new(),
                s: Scalar::new(),
            },
        };
        let dup_packet = Packet {
            version: WIRE_VERSION,
            msg: Message::DkgPublicShares(dup_public_shares.clone()),
            sig: Default::default(),
        };

        coordinator.gather_public_shares(&dup_packet).unwrap();
        assert_eq!(1, coordinator.dkg_public_shares.len());
        assert_eq!(
            public_shares,
            coordinator
                .dkg_public_shares
                .iter()
                .next()
                .unwrap()
                .1
                .clone()
        );

        // A malformed commitment is refused at receipt, naming the sender, and leaves nothing
        // cached. This used to be accepted, and the empty polynomial then sat in
        // `party_polynomials` until a signing round indexed it.
        //
        // From signer 1, not 0: validation runs after the duplicate check, so a second message
        // from a signer already recorded is suppressed before it is ever validated.
        let malformed = DkgPublicShares {
            dkg_id: 1,
            signer_id: 1,
            comms: vec![(
                0,
                PolyCommitment {
                    id: ID::new(&Scalar::new(), &Scalar::new(), &ctx, &mut rng),
                    poly: vec![],
                },
            )],
            kex_public_key: Point::from(Scalar::random(&mut rng)),
            kex_proof: schnorr::Proof {
                R: Point::new(),
                s: Scalar::new(),
            },
        };
        let err = coordinator
            .gather_public_shares(&Packet {
                version: WIRE_VERSION,
                msg: Message::DkgPublicShares(malformed),
                sig: Default::default(),
            })
            .expect_err("a malformed commitment must be refused, naming the sender");
        assert!(
            matches!(err, Error::DkgPublicSharesInvalid(1)),
            "expected DkgPublicSharesInvalid(1), got {err:?}"
        );
        assert_eq!(
            1,
            coordinator.dkg_public_shares.len(),
            "signer 0's valid share stays; signer 1's refused one is not added"
        );
        assert_eq!(
            coordinator.get_state(),
            State::Idle,
            "a refused message must end the round"
        );
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn commitment_for_another_signers_party_v1() {
        refused_and_failed(
            crate::state_machine::coordinator::test::commitment_for_another_signers_party::<
                FrostCoordinator<v1::Aggregator>,
                v1::Signer,
            >(),
        );
    }

    #[test]
    fn commitment_for_another_signers_party_v2() {
        refused_and_failed(
            crate::state_machine::coordinator::test::commitment_for_another_signers_party::<
                FrostCoordinator<v2::Aggregator>,
                v2::Signer,
            >(),
        );
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn dkg_private_share_v1() {
        dkg_private_share::<v1::Aggregator, v1::Signer>();
    }

    #[test]
    fn dkg_private_share_v2() {
        dkg_private_share::<v2::Aggregator, v2::Signer>();
    }

    /// test basic insertion and detection of duplicates for DkgPrivateShares
    fn dkg_private_share<Aggregator: AggregatorTrait, Signer: SignerTrait>() {
        let (coordinators, _) = setup::<FrostCoordinator<Aggregator>, Signer>(2, 1);
        let mut coordinator: FrostCoordinator<Aggregator> = coordinators[0].clone();

        coordinator.state = State::DkgPrivateGather;
        // a party of signer 0: its key in v1, itself in v2
        let signer_key_ids = &coordinator.config.public_keys.signer_key_ids;
        let party_id = (0..2)
            .find(|id| Aggregator::signer_owns_party(0, *id, signer_key_ids))
            .unwrap();

        let private_share = DkgPrivateShares {
            dkg_id: 0,
            signer_id: 0,
            shares: vec![(party_id, HashMap::new())],
        };
        let packet = Packet {
            version: WIRE_VERSION,
            msg: Message::DkgPrivateShares(private_share.clone()),
            sig: Default::default(),
        };
        coordinator.gather_private_shares(&packet).unwrap();
        assert_eq!(1, coordinator.dkg_private_shares.len());

        // check that a duplicate private share is ignored
        let dup_private_share = DkgPrivateShares {
            dkg_id: 0,
            signer_id: 0,
            shares: vec![(party_id, HashMap::new())],
        };
        let packet = Packet {
            version: WIRE_VERSION,
            msg: Message::DkgPrivateShares(dup_private_share.clone()),
            sig: Default::default(),
        };
        coordinator.gather_private_shares(&packet).unwrap();
        assert_eq!(1, coordinator.dkg_private_shares.len());
        assert_eq!(
            private_share,
            coordinator
                .dkg_private_shares
                .iter()
                .next()
                .unwrap()
                .1
                .clone()
        );
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn nonce_response_v1() {
        nonce_response::<v1::Aggregator, v1::Signer>();
    }

    #[test]
    fn nonce_response_v2() {
        nonce_response::<v2::Aggregator, v2::Signer>();
    }

    /// test basic insertion and detection of duplicates for NonceResponse
    fn nonce_response<Aggregator: AggregatorTrait, Signer: SignerTrait>() {
        let mut rng = OsRng;
        let (coordinators, _) = setup::<FrostCoordinator<Aggregator>, Signer>(2, 1);
        let mut coordinator: FrostCoordinator<Aggregator> = coordinators[0].clone();
        let signature_type = SignatureType::Frost;
        let message = vec![0u8];
        coordinator.state = State::NonceGather(signature_type);
        // A key from round 0 over every signer, so the participation check passes
        coordinator.key = Some(KeyState {
            dkg_id: 0,
            aggregate_public_key: Point::from(Scalar::random(&mut rng)),
            party_polynomials: Default::default(),
            signer_ids: (0..coordinator.config.num_signers).collect(),
        });

        let nonce_response = NonceResponse {
            dkg_id: 0,
            sign_id: 0,
            sign_iter_id: 0,
            signer_id: 0,
            key_ids: vec![1u32],
            nonces: vec![PublicNonce {
                D: Point::from(Scalar::random(&mut rng)),
                E: Point::from(Scalar::random(&mut rng)),
            }],
            message: message.clone(),
        };
        let packet = Packet {
            version: WIRE_VERSION,
            msg: Message::NonceResponse(nonce_response.clone()),
            sig: Default::default(),
        };
        coordinator.gather_nonces(&packet, signature_type).unwrap();
        assert_eq!(1, coordinator.public_nonces.len());

        // check that a duplicate private share is ignored
        let dup_nonce_response = NonceResponse {
            dkg_id: 0,
            sign_id: 0,
            sign_iter_id: 0,
            signer_id: 0,
            key_ids: vec![1u32],
            nonces: vec![PublicNonce {
                D: Point::from(Scalar::random(&mut rng)),
                E: Point::from(Scalar::random(&mut rng)),
            }],
            message: message.clone(),
        };
        let packet = Packet {
            version: WIRE_VERSION,
            msg: Message::NonceResponse(dup_nonce_response.clone()),
            sig: Default::default(),
        };
        coordinator.gather_nonces(&packet, signature_type).unwrap();
        assert_eq!(1, coordinator.public_nonces.len());
        assert_eq!(
            nonce_response,
            coordinator.public_nonces.iter().next().unwrap().1.clone()
        );
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn sig_share_v1() {
        sig_share::<v1::Aggregator, v1::Signer>();
    }

    #[test]
    fn sig_share_v2() {
        sig_share::<v2::Aggregator, v2::Signer>();
    }

    /// test basic insertion and detection of duplicates for SignatureShareResponse
    fn sig_share<Aggregator: AggregatorTrait, Signer: SignerTrait>() {
        let mut rng = OsRng;
        let (coordinators, _) = setup::<FrostCoordinator<Aggregator>, Signer>(2, 1);
        let mut coordinator = coordinators[0].clone();
        let signature_type = SignatureType::Frost;

        coordinator.ids_to_await = (0..coordinator.config.num_signers).collect();
        coordinator.state = State::SigShareGather(signature_type);
        // A key from round 0 over every signer, so the participation check passes
        coordinator.key = Some(KeyState {
            dkg_id: 0,
            aggregate_public_key: Point::from(Scalar::random(&mut rng)),
            party_polynomials: Default::default(),
            signer_ids: (0..coordinator.config.num_signers).collect(),
        });

        let nonce_response = NonceResponse {
            dkg_id: 0,
            sign_id: 0,
            sign_iter_id: 0,
            signer_id: 0,
            key_ids: vec![1],
            nonces: vec![PublicNonce {
                D: Point::from(Scalar::random(&mut rng)),
                E: Point::from(Scalar::random(&mut rng)),
            }],
            message: coordinator.message.clone(),
        };
        // signer 0 has the key 1, and its share is for the party its nonce is for
        let party_id = Aggregator::nonce_party_ids(0, &[1])[0];
        let signature_share = SignatureShare {
            id: party_id,
            z_i: Scalar::random(&mut rng),
            key_ids: vec![1],
        };
        let sig_share_response = SignatureShareResponse {
            dkg_id: 0,
            sign_id: 0,
            sign_iter_id: 0,
            signer_id: 0,
            signature_shares: vec![signature_share.clone()],
        };
        let packet = Packet {
            version: WIRE_VERSION,
            msg: Message::SignatureShareResponse(sig_share_response.clone()),
            sig: Default::default(),
        };
        // a share from a signer that sent no nonce is ignored
        coordinator
            .gather_sig_shares(&packet, signature_type)
            .unwrap();
        assert_eq!(0, coordinator.signature_shares.len());

        coordinator.public_nonces.insert(0, nonce_response);
        coordinator
            .gather_sig_shares(&packet, signature_type)
            .unwrap();
        assert_eq!(1, coordinator.signature_shares.len());

        // check that a duplicate private share is ignored
        let dup_signature_share = SignatureShare {
            id: party_id,
            z_i: Scalar::random(&mut rng),
            key_ids: vec![1],
        };
        let dup_sig_share_response = SignatureShareResponse {
            dkg_id: 0,
            sign_id: 0,
            sign_iter_id: 0,
            signer_id: 0,
            signature_shares: vec![dup_signature_share.clone()],
        };
        let packet = Packet {
            version: WIRE_VERSION,
            msg: Message::SignatureShareResponse(dup_sig_share_response.clone()),
            sig: Default::default(),
        };
        coordinator
            .gather_sig_shares(&packet, signature_type)
            .unwrap();
        assert_eq!(1, coordinator.signature_shares.len());
        assert_eq!(
            vec![signature_share],
            coordinator
                .signature_shares
                .iter()
                .next()
                .unwrap()
                .1
                .clone()
        );
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn run_dkg_sign_v1() {
        run_dkg_sign::<FrostCoordinator<v1::Aggregator>, v1::Signer>(5, 2);
    }

    #[test]
    fn run_dkg_sign_v2() {
        run_dkg_sign::<FrostCoordinator<v2::Aggregator>, v2::Signer>(5, 2);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn sign_threshold_sign_v1() {
        sign_threshold_sign::<v1::Aggregator, v1::Signer>();
    }

    #[test]
    fn sign_threshold_sign_v2() {
        sign_threshold_sign::<v2::Aggregator, v2::Signer>();
    }

    fn sign_threshold_sign<Aggregator: AggregatorTrait, Signer: SignerTrait>() {
        let (mut coordinators, mut signers) = run_dkg::<FrostCoordinator<Aggregator>, Signer>(5, 2);

        // Require all key_ids to participate in the signing round.
        for coordinator in &mut coordinators {
            coordinator.config.sign_threshold = coordinator.config.num_keys;
        }

        let msg = "It was many and many a year ago, in a kingdom by the sea"
            .as_bytes()
            .to_vec();
        let signature_type = SignatureType::Frost;
        let message = coordinators
            .first_mut()
            .unwrap()
            .start_signing_round(&msg, signature_type, None)
            .unwrap();
        assert_eq!(
            coordinators.first().unwrap().state,
            State::NonceGather(signature_type)
        );

        // Drive nonce gathering: every signer responds, so we should reach the threshold.
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &[message]);
        assert!(operation_results.is_empty());
        for coordinator in &coordinators {
            assert_eq!(coordinator.state, State::SigShareGather(signature_type));
        }

        // All signers contributed nonces.
        for coordinator in &coordinators {
            assert_eq!(coordinator.public_nonces.len(), signers.len());
        }

        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(outbound_messages[0].msg, Message::SignatureShareRequest(_)),
            "Expected SignatureShareRequest message"
        );

        // Drive sig share gathering and aggregation.
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);

        for coordinator in &coordinators {
            assert_eq!(coordinator.signature_shares.len(), signers.len());
        }

        assert!(outbound_messages.is_empty());
        assert_eq!(operation_results.len(), 1);
        let OperationResult::Sign(sig) = &operation_results[0] else {
            panic!("Expected Signature Operation result")
        };
        assert!(sig.verify(
            &coordinators
                .first()
                .unwrap()
                .get_aggregate_public_key()
                .expect("No aggregate public key set!"),
            &msg
        ));
        for coordinator in &coordinators {
            assert_eq!(coordinator.state, State::Idle);
        }
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn check_signature_shares_v1() {
        check_signature_shares::<FrostCoordinator<v1::Aggregator>, v1::Signer>(
            5,
            1,
            SignatureType::Frost,
            vec![1],
        );
        check_signature_shares::<FrostCoordinator<v1::Aggregator>, v1::Signer>(
            5,
            1,
            SignatureType::Schnorr,
            vec![1],
        );
        check_signature_shares::<FrostCoordinator<v1::Aggregator>, v1::Signer>(
            5,
            1,
            SignatureType::Taproot(None),
            vec![1],
        );
        check_signature_shares::<FrostCoordinator<v1::Aggregator>, v1::Signer>(
            5,
            1,
            SignatureType::Taproot(Some([23u8; 32])),
            vec![1],
        );
    }

    #[test]
    fn check_signature_shares_v2() {
        check_signature_shares::<FrostCoordinator<v2::Aggregator>, v2::Signer>(
            5,
            2,
            SignatureType::Frost,
            vec![0],
        );
        check_signature_shares::<FrostCoordinator<v2::Aggregator>, v2::Signer>(
            5,
            2,
            SignatureType::Schnorr,
            vec![0],
        );
        check_signature_shares::<FrostCoordinator<v2::Aggregator>, v2::Signer>(
            5,
            2,
            SignatureType::Taproot(None),
            vec![0],
        );
        check_signature_shares::<FrostCoordinator<v2::Aggregator>, v2::Signer>(
            5,
            2,
            SignatureType::Taproot(Some([23u8; 32])),
            vec![0],
        );
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn bad_signature_share_request_v1() {
        bad_signature_share_request::<FrostCoordinator<v1::Aggregator>, v1::Signer>(5, 2);
    }

    #[test]
    fn bad_signature_share_request_v2() {
        bad_signature_share_request::<FrostCoordinator<v2::Aggregator>, v2::Signer>(5, 2);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn invalid_nonce_v1() {
        invalid_nonce::<FrostCoordinator<v1::Aggregator>, v1::Signer>(5, 2);
    }

    #[test]
    fn invalid_nonce_v2() {
        invalid_nonce::<FrostCoordinator<v2::Aggregator>, v2::Signer>(5, 2);
    }

    #[test]
    fn process_inbound_messages_v2() {
        run_dkg_sign::<FrostCoordinator<v2::Aggregator>, v2::Signer>(5, 2);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn old_round_ids_are_ignored_v1() {
        old_round_ids_are_ignored::<v1::Aggregator, v1::Signer>();
    }

    #[test]
    fn old_round_ids_are_ignored_v2() {
        old_round_ids_are_ignored::<v2::Aggregator, v2::Signer>();
    }

    fn old_round_ids_are_ignored<Aggregator: AggregatorTrait, Signer: SignerTrait>() {
        let (coordinators, _) = run_dkg::<FrostCoordinator<Aggregator>, Signer>(3, 10);
        let mut coordinator = coordinators[0].clone();
        let id: u64 = 10;
        let old_id = id - 1;
        coordinator.current_dkg_id = id;
        coordinator.current_sign_id = id;
        coordinator.current_sign_iter_id = id;
        let key_dkg_id = coordinator.key.as_ref().unwrap().dkg_id;
        // Attempt to start an old DKG round
        let (packet, result) = coordinator
            .process(&Packet {
                version: WIRE_VERSION,
                sig: vec![],
                msg: Message::DkgBegin(DkgBegin {
                    dkg_id: old_id,
                    key_dkg_id: None,
                }),
            })
            .unwrap();
        assert!(packet.is_none());
        assert!(result.is_none());
        assert_eq!(coordinator.state, State::Idle);
        assert_eq!(coordinator.current_dkg_id, id);

        // Attempt to start the same DKG round
        let (packet, result) = coordinator
            .process(&Packet {
                version: WIRE_VERSION,
                sig: vec![],
                msg: Message::DkgBegin(DkgBegin {
                    dkg_id: id,
                    key_dkg_id: None,
                }),
            })
            .unwrap();
        assert!(packet.is_none());
        assert!(result.is_none());
        assert_eq!(coordinator.state, State::Idle);
        assert_eq!(coordinator.current_dkg_id, id);

        // Attempt to start an old Sign round
        let (packet, result) = coordinator
            .process(&Packet {
                version: WIRE_VERSION,
                sig: vec![],
                msg: Message::NonceRequest(NonceRequest {
                    dkg_id: key_dkg_id,
                    sign_id: old_id,
                    message: vec![],
                    sign_iter_id: id,
                    signature_type: SignatureType::Frost,
                }),
            })
            .unwrap();
        assert!(packet.is_none());
        assert!(result.is_none());
        assert_eq!(coordinator.state, State::Idle);
        assert_eq!(coordinator.current_sign_id, id);

        // Attempt to start the same Sign round
        let (packet, result) = coordinator
            .process(&Packet {
                version: WIRE_VERSION,
                sig: vec![],
                msg: Message::NonceRequest(NonceRequest {
                    dkg_id: key_dkg_id,
                    sign_id: id,
                    message: vec![],
                    sign_iter_id: id,
                    signature_type: SignatureType::Frost,
                }),
            })
            .unwrap();
        assert!(packet.is_none());
        assert!(result.is_none());
        assert_eq!(coordinator.state, State::Idle);
        assert_eq!(coordinator.current_sign_id, id);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn empty_public_shares_v1() {
        empty_public_shares::<FrostCoordinator<v1::Aggregator>, v1::Signer>(5, 2);
    }

    #[test]
    fn empty_public_shares_v2() {
        empty_public_shares::<FrostCoordinator<v2::Aggregator>, v2::Signer>(5, 2);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn empty_private_shares_v1() {
        empty_private_shares::<FrostCoordinator<v1::Aggregator>, v1::Signer>(5, 2);
    }

    #[test]
    fn empty_private_shares_v2() {
        empty_private_shares::<FrostCoordinator<v2::Aggregator>, v2::Signer>(5, 2);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn verify_packet_sigs_v1() {
        verify_packet_sigs::<FrostCoordinator<v1::Aggregator>, v1::Signer>();
    }

    #[test]
    fn verify_packet_sigs_v2() {
        verify_packet_sigs::<FrostCoordinator<v2::Aggregator>, v2::Signer>();
    }

    #[test]
    fn bad_message_private_key_v2() {
        bad_message_private_key::<FrostCoordinator<v2::Aggregator>>();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn another_version_is_refused_v1() {
        another_version_is_refused::<FrostCoordinator<v1::Aggregator>, v1::Signer>();
    }

    #[test]
    fn another_version_is_refused_v2() {
        another_version_is_refused::<FrostCoordinator<v2::Aggregator>, v2::Signer>();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn btc_sign_verify_v1() {
        btc_sign_verify::<FrostCoordinator<v1::Aggregator>, v1::Signer>(5, 2);
    }

    #[test]
    fn btc_sign_verify_v2() {
        btc_sign_verify::<FrostCoordinator<v2::Aggregator>, v2::Signer>(5, 2);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn equivocating_public_shares_v1() {
        equivocating_public_shares::<FrostCoordinator<v1::Aggregator>, v1::Signer>(4, 2);
    }

    #[test]
    fn equivocating_public_shares_v2() {
        equivocating_public_shares::<FrostCoordinator<v2::Aggregator>, v2::Signer>(4, 2);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn equivocating_public_shares_to_coordinator_v1() {
        crate::state_machine::coordinator::test::equivocating_public_shares_to_coordinator::<
            FrostCoordinator<v1::Aggregator>,
            v1::Signer,
        >(4, 2);
    }

    #[test]
    fn equivocating_public_shares_to_coordinator_v2() {
        crate::state_machine::coordinator::test::equivocating_public_shares_to_coordinator::<
            FrostCoordinator<v2::Aggregator>,
            v2::Signer,
        >(4, 2);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn private_begin_digest_mismatch_v1() {
        private_begin_digest_mismatch::<FrostCoordinator<v1::Aggregator>, v1::Signer>(4, 2);
    }

    #[test]
    fn private_begin_digest_mismatch_v2() {
        private_begin_digest_mismatch::<FrostCoordinator<v2::Aggregator>, v2::Signer>(4, 2);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn equivocating_private_shares_v1() {
        equivocating_private_shares::<FrostCoordinator<v1::Aggregator>, v1::Signer>(4, 2);
    }

    #[test]
    fn equivocating_private_shares_v2() {
        equivocating_private_shares::<FrostCoordinator<v2::Aggregator>, v2::Signer>(4, 2);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn end_begin_digest_mismatch_v1() {
        end_begin_digest_mismatch::<FrostCoordinator<v1::Aggregator>, v1::Signer>(4, 2);
    }

    #[test]
    fn end_begin_digest_mismatch_v2() {
        end_begin_digest_mismatch::<FrostCoordinator<v2::Aggregator>, v2::Signer>(4, 2);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn sign_request_with_wrong_key_ids_v1() {
        sign_request_with_wrong_key_ids::<FrostCoordinator<v1::Aggregator>, v1::Signer>(4, 2);
    }

    #[test]
    fn sign_request_with_wrong_key_ids_v2() {
        sign_request_with_wrong_key_ids::<FrostCoordinator<v2::Aggregator>, v2::Signer>(4, 2);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn v1_abort_inputs_are_refused_v1() {
        let name = module_path!().split_once("::").unwrap().1;
        crate::state_machine::coordinator::test::in_subprocess(
            &format!("{name}::v1_abort_inputs_are_refused_v1"),
            || {
                crate::state_machine::coordinator::test::v1_abort_inputs_are_refused::<
                    FrostCoordinator<v1::Aggregator>,
                    v1::Signer,
                >(4, 2)
            },
        );
    }

    #[test]
    fn v1_abort_inputs_are_refused_v2() {
        let name = module_path!().split_once("::").unwrap().1;
        crate::state_machine::coordinator::test::in_subprocess(
            &format!("{name}::v1_abort_inputs_are_refused_v2"),
            || {
                crate::state_machine::coordinator::test::v1_abort_inputs_are_refused::<
                    FrostCoordinator<v2::Aggregator>,
                    v2::Signer,
                >(4, 2)
            },
        );
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn failed_rekey_keeps_key_v1() {
        crate::state_machine::coordinator::test::failed_rekey_keeps_key::<
            FrostCoordinator<v1::Aggregator>,
            v1::Signer,
        >(4, 2);
    }

    #[test]
    fn failed_rekey_keeps_key_v2() {
        crate::state_machine::coordinator::test::failed_rekey_keeps_key::<
            FrostCoordinator<v2::Aggregator>,
            v2::Signer,
        >(4, 2);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn failed_compute_secrets_keeps_key_v1() {
        crate::state_machine::coordinator::test::failed_compute_secrets_keeps_key::<
            FrostCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn failed_compute_secrets_keeps_key_v2() {
        crate::state_machine::coordinator::test::failed_compute_secrets_keeps_key::<
            FrostCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn stuck_rekey_abandoned_by_signing_v1() {
        crate::state_machine::coordinator::test::stuck_rekey_abandoned_by_signing::<
            FrostCoordinator<v1::Aggregator>,
            v1::Signer,
        >(4, 2);
    }

    #[test]
    fn stuck_rekey_abandoned_by_signing_v2() {
        crate::state_machine::coordinator::test::stuck_rekey_abandoned_by_signing::<
            FrostCoordinator<v2::Aggregator>,
            v2::Signer,
        >(4, 2);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn reset_keeps_key_v1() {
        crate::state_machine::coordinator::test::reset_keeps_key::<
            FrostCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn reset_keeps_key_v2() {
        crate::state_machine::coordinator::test::reset_keeps_key::<
            FrostCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn repeated_rekey_v1() {
        crate::state_machine::coordinator::test::repeated_rekey::<
            FrostCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn repeated_rekey_v2() {
        crate::state_machine::coordinator::test::repeated_rekey::<
            FrostCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn dkg_ids_strictly_increase_v1() {
        crate::state_machine::coordinator::test::dkg_ids_strictly_increase::<
            FrostCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn dkg_ids_strictly_increase_v2() {
        crate::state_machine::coordinator::test::dkg_ids_strictly_increase::<
            FrostCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn restored_key_signs_v1() {
        crate::state_machine::coordinator::test::restored_key_signs::<
            FrostCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn restored_key_signs_v2() {
        crate::state_machine::coordinator::test::restored_key_signs::<
            FrostCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn split_rounds_keep_the_coordinators_key_v1() {
        crate::state_machine::coordinator::test::split_rounds_keep_the_coordinators_key::<
            FrostCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn split_rounds_keep_the_coordinators_key_v2() {
        crate::state_machine::coordinator::test::split_rounds_keep_the_coordinators_key::<
            FrostCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn keyless_coordinator_does_not_drop_keys_v1() {
        crate::state_machine::coordinator::test::keyless_coordinator_does_not_drop_keys::<
            FrostCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn keyless_coordinator_does_not_drop_keys_v2() {
        crate::state_machine::coordinator::test::keyless_coordinator_does_not_drop_keys::<
            FrostCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn replayed_request_keeps_the_newer_key_v1() {
        crate::state_machine::coordinator::test::replayed_request_keeps_the_newer_key::<
            FrostCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn replayed_request_keeps_the_newer_key_v2() {
        crate::state_machine::coordinator::test::replayed_request_keeps_the_newer_key::<
            FrostCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn replayed_request_does_not_end_a_later_round_v1() {
        crate::state_machine::coordinator::test::replayed_request_does_not_end_a_later_round::<
            FrostCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn replayed_request_does_not_end_a_later_round_v2() {
        crate::state_machine::coordinator::test::replayed_request_does_not_end_a_later_round::<
            FrostCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn signing_round_is_bound_to_its_key_v1() {
        crate::state_machine::coordinator::test::signing_round_is_bound_to_its_key::<
            FrostCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn signing_round_is_bound_to_its_key_v2() {
        crate::state_machine::coordinator::test::signing_round_is_bound_to_its_key::<
            FrostCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn duplicate_request_keeps_the_nonces_v1() {
        crate::state_machine::coordinator::test::duplicate_request_keeps_the_nonces::<
            FrostCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn duplicate_request_keeps_the_nonces_v2() {
        crate::state_machine::coordinator::test::duplicate_request_keeps_the_nonces::<
            FrostCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn sign_ids_strictly_increase_v1() {
        crate::state_machine::coordinator::test::sign_ids_strictly_increase::<
            FrostCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn sign_ids_strictly_increase_v2() {
        crate::state_machine::coordinator::test::sign_ids_strictly_increase::<
            FrostCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn stale_sign_id_does_not_end_a_dkg_round_v1() {
        crate::state_machine::coordinator::test::stale_sign_id_does_not_end_a_dkg_round::<
            FrostCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn stale_sign_id_does_not_end_a_dkg_round_v2() {
        crate::state_machine::coordinator::test::stale_sign_id_does_not_end_a_dkg_round::<
            FrostCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn signing_rounds_are_counted_per_key_v1() {
        crate::state_machine::coordinator::test::signing_rounds_are_counted_per_key::<
            FrostCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn signing_rounds_are_counted_per_key_v2() {
        crate::state_machine::coordinator::test::signing_rounds_are_counted_per_key::<
            FrostCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn new_signer_joins_a_dkg_round_v1() {
        crate::state_machine::coordinator::test::new_signer_joins_a_dkg_round::<
            FrostCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn new_signer_joins_a_dkg_round_v2() {
        crate::state_machine::coordinator::test::new_signer_joins_a_dkg_round::<
            FrostCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn shares_for_another_round_are_ignored_v1() {
        crate::state_machine::coordinator::test::shares_for_another_round_are_ignored::<
            FrostCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn shares_for_another_round_are_ignored_v2() {
        crate::state_machine::coordinator::test::shares_for_another_round_are_ignored::<
            FrostCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn missed_request_ends_a_later_round_once_v1() {
        crate::state_machine::coordinator::test::missed_request_ends_a_later_round_once::<
            FrostCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn missed_request_ends_a_later_round_once_v2() {
        crate::state_machine::coordinator::test::missed_request_ends_a_later_round_once::<
            FrostCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn recovery_from_a_very_high_sign_id_v1() {
        crate::state_machine::coordinator::test::recovery_from_a_very_high_sign_id::<
            FrostCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn recovery_from_a_very_high_sign_id_v2() {
        crate::state_machine::coordinator::test::recovery_from_a_very_high_sign_id::<
            FrostCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn signers_given_a_key_v1() {
        crate::state_machine::coordinator::test::signers_given_a_key::<
            FrostCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn signers_given_a_key_v2() {
        crate::state_machine::coordinator::test::signers_given_a_key::<
            FrostCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn wrong_nonce_count_excludes_the_signer_v1() {
        crate::state_machine::coordinator::test::wrong_nonce_count_excludes_the_signer::<
            FrostCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn wrong_nonce_count_excludes_the_signer_v2() {
        crate::state_machine::coordinator::test::wrong_nonce_count_excludes_the_signer::<
            FrostCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn aggregate_nonce_is_the_signatures_v1() {
        aggregate_nonce_is_the_signatures::<v1::Aggregator, v1::Signer>();
    }

    #[test]
    fn aggregate_nonce_is_the_signatures_v2() {
        aggregate_nonce_is_the_signatures::<v2::Aggregator, v2::Signer>();
    }

    /// The aggregate nonce that the coordinator computes and logs once it has the nonces is the one
    /// in the signature
    fn aggregate_nonce_is_the_signatures<Aggregator: AggregatorTrait, SignerType: SignerTrait>() {
        let (mut coordinators, mut signers) =
            run_dkg::<FrostCoordinator<Aggregator>, SignerType>(5, 2);
        let result = crate::state_machine::coordinator::test::run_sign(
            &mut coordinators,
            &mut signers,
            b"nonce",
            SignatureType::Frost,
        );
        let OperationResult::Sign(signature) = result else {
            panic!("expected a signature, got {result:?}");
        };
        assert_eq!(
            coordinators[0].compute_aggregate_nonce().unwrap(),
            signature.R
        );
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn shares_the_signers_ignore_are_refused_v1() {
        shares_the_signers_ignore_are_refused::<v1::Aggregator, v1::Signer>();
    }

    #[test]
    fn shares_the_signers_ignore_are_refused_v2() {
        shares_the_signers_ignore_are_refused::<v2::Aggregator, v2::Signer>();
    }

    /// Shares which the other signers ignore end the round and name their sender, and a held key
    /// still signs.  As a second message from a signer they end nothing.
    fn shares_the_signers_ignore_are_refused<
        Aggregator: AggregatorTrait,
        SignerType: SignerTrait,
    >() {
        use crate::state_machine::coordinator::test::{
            drive_with_tamper, run_sign, REFUSED_SHARES,
        };
        for (name, public, tamper) in REFUSED_SHARES {
            let (mut coordinators, mut signers) =
                run_dkg::<FrostCoordinator<Aggregator>, SignerType>(5, 2);
            coordinators.truncate(1);
            let start = coordinators[0].start_dkg_round(None).unwrap();
            let results = drive_with_tamper(&mut coordinators, &mut signers, &[start], tamper);
            let named = match results.as_slice() {
                [OperationResult::DkgError(DkgError::DkgPublicSharesInvalid(id))] if public => *id,
                [OperationResult::DkgError(DkgError::DkgPrivateSharesInvalid(id))] if !public => {
                    *id
                }
                other => panic!("{name}: {other:?}"),
            };
            assert_eq!(named, 0, "{name}");
            assert_eq!(coordinators[0].state, State::Idle, "{name}");
            run_sign(
                &mut coordinators,
                &mut signers,
                b"held key",
                SignatureType::Frost,
            );

            // the same message, sent after a proper one that was accepted
            let coordinator = &mut coordinators[0];
            let start = coordinator.start_dkg_round(None).unwrap();
            let mut rng = OsRng;
            let mut shares = vec![];
            for signer in signers.iter_mut() {
                shares.extend(
                    signer
                        .process_inbound_messages(std::slice::from_ref(&start), &mut rng)
                        .unwrap(),
                );
            }
            if !public {
                let packets = shares.clone();
                let mut done = None;
                for packet in &packets {
                    done = done.or(coordinator.process(packet).unwrap().0);
                }
                let done = done.expect("a DkgPublicSharesDone");
                let mut begin = None;
                for signer in signers.iter_mut() {
                    signer.process_inbound_messages(&packets, &mut rng).unwrap();
                    for ack in signer
                        .process_inbound_messages(std::slice::from_ref(&done), &mut rng)
                        .unwrap()
                    {
                        begin = begin.or(coordinator.process(&ack).unwrap().0);
                    }
                }
                let begin = begin.expect("a DkgPrivateBegin");
                shares.clear();
                for signer in signers.iter_mut() {
                    shares.extend(
                        signer
                            .process_inbound_messages(std::slice::from_ref(&begin), &mut rng)
                            .unwrap(),
                    );
                }
            }
            let mut second = shares[0].clone();
            tamper(&mut second.msg);
            assert_ne!(second.msg, shares[0].msg, "{name}");
            let (_, result) = coordinator.process(&shares[0]).unwrap();
            assert!(result.is_none(), "{name}: {result:?}");
            let before = coordinator.save();
            let (_, result) = coordinator.process(&second).unwrap();
            assert!(result.is_none(), "{name}: {result:?}");
            assert_eq!(coordinator.save(), before, "{name}");
        }
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn finished_round_leaves_signers_nothing_v1() {
        crate::state_machine::coordinator::test::finished_round_leaves_signers_nothing::<
            FrostCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn finished_round_leaves_signers_nothing_v2() {
        crate::state_machine::coordinator::test::finished_round_leaves_signers_nothing::<
            FrostCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn old_dkg_end_begin_does_not_end_a_later_round_v1() {
        crate::state_machine::coordinator::test::old_dkg_end_begin_does_not_end_a_later_round::<
            FrostCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn old_dkg_end_begin_does_not_end_a_later_round_v2() {
        crate::state_machine::coordinator::test::old_dkg_end_begin_does_not_end_a_later_round::<
            FrostCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    /// A response whose shares are not for its signer's own parties, in the order of its nonces,
    /// is ignored like one with the wrong key IDs.  If it were aggregated, the aggregator would
    /// name honest parties.  The signer's proper response is still accepted afterwards.
    fn shares_for_other_parties_are_ignored<
        Aggregator: AggregatorTrait,
        SignerType: SignerTrait,
    >() {
        let msg = b"message";
        let (mut coordinators, mut signers) =
            run_dkg::<FrostCoordinator<Aggregator>, SignerType>(5, 2);
        let key = coordinators[0].get_aggregate_public_key().unwrap();
        let request = coordinators[0]
            .start_signing_round(msg, SignatureType::Frost, None)
            .unwrap();
        let (share_requests, results) =
            feedback_messages(&mut coordinators, &mut signers, &[request]);
        assert!(results.is_empty(), "{results:?}");

        // every signer answers, and the answers of signer 0 are kept back
        let mut kept_back = vec![];
        let mut rng = OsRng;
        let mut responses = vec![];
        for signer in signers.iter_mut() {
            let replies = signer
                .process_inbound_messages(&share_requests, &mut rng)
                .unwrap();
            if signer.signer_id == 0 {
                kept_back = replies;
            } else {
                responses.extend(replies);
            }
        }
        let [proper] = kept_back.as_slice() else {
            panic!("expected one response from signer 0, got {kept_back:?}");
        };
        let Message::SignatureShareResponse(response) = &proper.msg else {
            panic!("expected a SignatureShareResponse, got {:?}", proper.msg);
        };
        let other_party = match &responses[0].msg {
            Message::SignatureShareResponse(other) => other.signature_shares[0].id,
            other => panic!("expected a SignatureShareResponse, got {other:?}"),
        };

        let mut under_another_party = response.clone();
        under_another_party.signature_shares[0].id = other_party;
        let mut one_share_twice = response.clone();
        let share = one_share_twice.signature_shares[0].clone();
        one_share_twice.signature_shares.push(share);
        let mut reversed = response.clone();
        reversed.signature_shares.reverse();
        let mut wrong = vec![under_another_party, one_share_twice];
        if reversed != *response {
            wrong.push(reversed);
        }

        let coordinator = &mut coordinators[0];
        for response in responses {
            let (_, result) = coordinator.process(&response).unwrap();
            assert!(result.is_none(), "{result:?}");
        }
        for response in wrong {
            let packet = Packet {
                version: WIRE_VERSION,
                msg: Message::SignatureShareResponse(response),
                sig: vec![],
            };
            let (_, result) = coordinator.process(&packet).unwrap();
            assert!(result.is_none(), "{result:?}");
            assert!(!coordinator.signature_shares.contains_key(&0));
            assert_eq!(
                coordinator.state,
                State::SigShareGather(SignatureType::Frost)
            );
        }

        let (_, result) = coordinator.process(proper).unwrap();
        let Some(OperationResult::Sign(signature)) = result else {
            panic!("expected a signature, got {result:?}");
        };
        assert!(signature.verify(&key, msg));
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn shares_for_other_parties_are_ignored_v1() {
        shares_for_other_parties_are_ignored::<v1::Aggregator, v1::Signer>();
    }

    #[test]
    fn shares_for_other_parties_are_ignored_v2() {
        shares_for_other_parties_are_ignored::<v2::Aggregator, v2::Signer>();
    }
}
