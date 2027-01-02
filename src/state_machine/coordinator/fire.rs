use hashbrown::{HashMap, HashSet};
use std::{collections::BTreeMap, time::Instant};
use tracing::{debug, error, info, warn};

use crate::{
    common::{check_party_public_shares, PolyCommitment, PublicNonce, Signature, SignatureShare},
    compute,
    curve::{
        ecdsa,
        point::{Point, G},
        scalar::Scalar,
    },
    net::{
        dkg_private_shares_digest, dkg_public_shares_digest, DkgBegin, DkgEnd, DkgEndBegin,
        DkgFailure, DkgPrivateBegin, DkgPrivateShares, DkgPrivateSharesDone, DkgPublicShares,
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
    util::{decrypt, make_shared_secret_from_key},
};

/// The coordinator for the FIRE algorithm
#[derive(Clone, Debug, PartialEq)]
pub struct Coordinator<Aggregator: AggregatorTrait> {
    /// common config fields
    config: Config,
    /// current DKG round ID
    pub current_dkg_id: u64,
    /// current signing round ID
    pub current_sign_id: u64,
    /// current signing iteration ID
    pub current_sign_iter_id: u64,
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
    signature_shares: BTreeMap<u32, Vec<SignatureShare>>,
    message_nonces: BTreeMap<Vec<u8>, SignRoundInfo>,
    signature: Option<Signature>,
    schnorr_proof: Option<SchnorrProof>,
    /// which signers we're currently waiting on for DKG
    pub dkg_wait_signer_ids: HashSet<u32>,
    /// the bytes that we're signing
    pub message: Vec<u8>,
    /// current state of the state machine
    pub state: State,
    /// Aggregator object
    aggregator: Aggregator,
    nonce_start: Option<Instant>,
    dkg_public_start: Option<Instant>,
    dkg_private_start: Option<Instant>,
    dkg_end_start: Option<Instant>,
    sign_start: Option<Instant>,
    malicious_signer_ids: HashSet<u32>,
    malicious_dkg_signer_ids: HashSet<u32>,
    /// coordinator public key
    pub coordinator_public_key: Option<ecdsa::PublicKey>,
}

impl<Aggregator: AggregatorTrait> Coordinator<Aggregator> {
    /// Check the timeout
    pub fn process_timeout(&mut self) -> Result<(Option<Packet>, Option<OperationResult>), Error> {
        let now = Instant::now();
        match self.state.clone() {
            State::Idle => {}
            State::DkgPublicDistribute => {}
            State::DkgPublicGather => {
                if let Some(start) = self.dkg_public_start {
                    if let Some(timeout) = self.config.dkg_public_timeout {
                        let elapsed = now.duration_since(start);
                        if elapsed > timeout {
                            // check dkg_threshold to determine if we can continue
                            let dkg_size = self.compute_dkg_public_size()?;

                            if self.config.dkg_threshold > dkg_size {
                                error!("Timeout gathering DkgPublicShares for dkg round {} signing round {} iteration {}, dkg_threshold not met ({dkg_size}/{}), unable to continue ({:?} > {:?})", self.current_dkg_id, self.current_sign_id, self.current_sign_iter_id, self.config.dkg_threshold, elapsed, timeout);
                                let wait = self.dkg_wait_signer_ids.iter().copied().collect();
                                return Ok((
                                    None,
                                    Some(OperationResult::DkgError(DkgError::DkgPublicTimeout(
                                        wait,
                                    ))),
                                ));
                            } else {
                                // we hit the timeout but met the threshold, continue
                                warn!("Timeout gathering DkgPublicShares for dkg round {} signing round {} iteration {}, dkg_threshold was met ({dkg_size}/{}), continue ({:?} > {:?})", self.current_dkg_id, self.current_sign_id, self.current_sign_iter_id, self.config.dkg_threshold, elapsed, timeout);
                                self.public_shares_gathered()?;
                                let packet = self.send_public_shares_done()?;
                                return Ok((Some(packet), None));
                            }
                        }
                    }
                }
            }
            State::DkgPublicSharesDoneDistribute => {}
            State::DkgPublicSharesDoneGather => {
                if let Some(start) = self.dkg_public_start {
                    if let Some(timeout) = self.config.dkg_public_timeout {
                        let elapsed = now.duration_since(start);
                        if elapsed > timeout {
                            error!("Timeout gathering DkgPublicSharesDoneAck for dkg round {}, not all signers responded  ({:?} > {:?})", self.current_dkg_id, elapsed, timeout);
                            let wait = self.dkg_wait_signer_ids.iter().copied().collect();
                            return Ok((
                                None,
                                Some(OperationResult::DkgError(DkgError::DkgPublicTimeout(wait))),
                            ));
                        }
                    }
                }
            }
            State::DkgPrivateDistribute => {}
            State::DkgPrivateGather => {
                if let Some(start) = self.dkg_private_start {
                    if let Some(timeout) = self.config.dkg_private_timeout {
                        let elapsed = now.duration_since(start);
                        if elapsed > timeout {
                            // check dkg_threshold to determine if we can continue
                            let dkg_size = self.compute_dkg_private_size()?;

                            if self.config.dkg_threshold > dkg_size {
                                error!("Timeout gathering DkgPrivateShares for dkg round {} signing round {} iteration {}, dkg_threshold not met ({dkg_size}/{}), unable to continue ({:?} > {:?})", self.current_dkg_id, self.current_sign_id, self.current_sign_iter_id, self.config.dkg_threshold, elapsed, timeout);
                                let wait = self.dkg_wait_signer_ids.iter().copied().collect();
                                return Ok((
                                    None,
                                    Some(OperationResult::DkgError(DkgError::DkgPrivateTimeout(
                                        wait,
                                    ))),
                                ));
                            } else {
                                // we hit the timeout but met the threshold, continue
                                warn!("Timeout gathering DkgPrivateShares for dkg round {} signing round {} iteration {}, dkg_threshold was met ({dkg_size}/{}), continue ({:?} > {:?})", self.current_dkg_id, self.current_sign_id, self.current_sign_iter_id, self.config.dkg_threshold, elapsed, timeout);
                                self.private_shares_gathered()?;
                                let packet = self.send_private_shares_done()?;
                                return Ok((Some(packet), None));
                            }
                        }
                    }
                }
            }
            State::DkgPrivateSharesDoneDistribute => {}
            State::DkgPrivateSharesDoneGather => {
                if let Some(start) = self.dkg_private_start {
                    if let Some(timeout) = self.config.dkg_private_timeout {
                        let elapsed = now.duration_since(start);
                        if elapsed > timeout {
                            error!("Timeout gathering DkgPrivateSharesDoneAck for dkg round {}, not all signers responded ({:?} > {:?})", self.current_dkg_id, elapsed, timeout);
                            let wait = self.dkg_wait_signer_ids.iter().copied().collect();
                            return Ok((
                                None,
                                Some(OperationResult::DkgError(DkgError::DkgPrivateTimeout(wait))),
                            ));
                        }
                    }
                }
            }
            State::DkgEndDistribute => {}
            State::DkgEndGather => {
                if let Some(start) = self.dkg_end_start {
                    if let Some(timeout) = self.config.dkg_end_timeout {
                        let elapsed = now.duration_since(start);
                        if elapsed > timeout {
                            error!("Timeout gathering DkgEnd for dkg round {} signing round {} iteration {}, unable to continue ({:?} > {:?})", self.current_dkg_id, self.current_sign_id, self.current_sign_iter_id, elapsed, timeout);
                            let wait = self.dkg_wait_signer_ids.iter().copied().collect();
                            return Ok((
                                None,
                                Some(OperationResult::DkgError(DkgError::DkgEndTimeout(wait))),
                            ));
                        }
                    }
                }
            }
            State::NonceRequest(_signature_type) => {}
            State::SigShareRequest(_signature_type) => {}
            State::NonceGather(_signature_type) => {
                if let Some(start) = self.nonce_start {
                    if let Some(timeout) = self.config.nonce_timeout {
                        let elapsed = now.duration_since(start);
                        if elapsed > timeout {
                            error!("Timeout gathering nonces for signing round {} iteration {}, unable to continue ({:?} > {:?})", self.current_sign_id, self.current_sign_iter_id, elapsed, timeout);
                            let recv = self
                                .message_nonces
                                .get(&self.message)
                                .ok_or(Error::MissingMessageNonceInfo)?
                                .sign_wait_signer_ids
                                .iter()
                                .copied()
                                .collect();
                            let mal = self.malicious_signer_ids.iter().copied().collect();
                            return Ok((
                                None,
                                Some(OperationResult::SignError(SignError::NonceTimeout(
                                    recv, mal,
                                ))),
                            ));
                        }
                    }
                }
            }
            State::SigShareGather(signature_type) => {
                if let Some(start) = self.sign_start {
                    if let Some(timeout) = self.config.sign_timeout {
                        let elapsed = now.duration_since(start);
                        if elapsed > timeout {
                            warn!("Timeout gathering signature shares for signing round {} iteration {} ({:?} > {:?})", self.current_sign_id, self.current_sign_iter_id, elapsed, timeout);
                            for signer_id in &self
                                .message_nonces
                                .get(&self.message)
                                .ok_or(Error::MissingMessageNonceInfo)?
                                .sign_wait_signer_ids
                            {
                                warn!("Mark signer {signer_id} as malicious");
                                self.malicious_signer_ids.insert(*signer_id);
                            }

                            let num_malicious_keys: u32 =
                                self.compute_num_key_ids(self.malicious_signer_ids.iter())?;

                            if self.config.num_keys - num_malicious_keys < self.config.threshold {
                                error!("Insufficient non-malicious signers, unable to continue");
                                let mal = self.malicious_signer_ids.iter().copied().collect();
                                return Ok((
                                    None,
                                    Some(OperationResult::SignError(
                                        SignError::InsufficientSigners(mal),
                                    )),
                                ));
                            }

                            // the same signing round again, in a new iteration
                            let sign_iter_id = self
                                .current_sign_iter_id
                                .checked_add(1)
                                .ok_or(Error::SignIdOverflow)?;
                            self.move_to(State::NonceRequest(signature_type))?;
                            self.current_sign_iter_id = sign_iter_id;
                            let packet = self.request_nonces(signature_type)?;
                            return Ok((Some(packet), None));
                        }
                    }
                }
            }
        }
        Ok((None, None))
    }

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
                    self.gather_public_shares(packet)?;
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
                    self.gather_private_shares(packet)?;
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
                            if let Some(schnorr_proof) = &self.schnorr_proof {
                                return Ok((
                                    None,
                                    Some(OperationResult::SignTaproot(SchnorrProof {
                                        r: schnorr_proof.r,
                                        s: schnorr_proof.s,
                                    })),
                                ));
                            } else {
                                return Ok((
                                    None,
                                    Some(OperationResult::SignError(SignError::Coordinator(
                                        Error::MissingSchnorrProof,
                                    ))),
                                ));
                            }
                        } else if let SignatureType::Schnorr = signature_type {
                            if let Some(schnorr_proof) = &self.schnorr_proof {
                                return Ok((
                                    None,
                                    Some(OperationResult::SignSchnorr(SchnorrProof {
                                        r: schnorr_proof.r,
                                        s: schnorr_proof.s,
                                    })),
                                ));
                            } else {
                                return Ok((
                                    None,
                                    Some(OperationResult::SignError(SignError::Coordinator(
                                        Error::MissingSchnorrProof,
                                    ))),
                                ));
                            }
                        } else if let Some(signature) = &self.signature {
                            return Ok((
                                None,
                                Some(OperationResult::Sign(Signature {
                                    R: signature.R,
                                    z: signature.z,
                                })),
                            ));
                        } else {
                            return Ok((
                                None,
                                Some(OperationResult::SignError(SignError::Coordinator(
                                    Error::MissingSignature,
                                ))),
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
        self.dkg_wait_signer_ids.clear();
        self.dkg_public_start = None;
        self.dkg_private_start = None;
        self.dkg_end_start = None;
    }

    /// The highest DKG round id this coordinator has seen: the round in progress or last run, or
    /// the round that produced the key, whichever is greater.  A new round must be above it.
    fn highest_dkg_id(&self) -> u64 {
        self.key.as_ref().map_or(self.current_dkg_id, |key| {
            self.current_dkg_id.max(key.dkg_id)
        })
    }

    /// The signers a DKG round builds the key over, as sent in `DkgEndBegin`: those whose private
    /// shares were accepted
    fn dkg_end_signer_ids(&self) -> Vec<u32> {
        self.dkg_private_shares.keys().cloned().collect()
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
        self.dkg_wait_signer_ids = (0..self.config.num_signers).collect();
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
        self.dkg_public_start = Some(Instant::now());
        Ok(dkg_begin_packet)
    }

    /// Ask signers to send DKG private shares
    pub fn start_private_shares(&mut self) -> Result<Packet, Error> {
        // only wait for signers that returned DkgPublicShares
        self.dkg_wait_signer_ids = self
            .dkg_public_shares
            .keys()
            .cloned()
            .collect::<HashSet<u32>>();
        info!(
            dkg_id = %self.current_dkg_id,
            "Starting Private Share Distribution"
        );

        let dkg_begin = DkgPrivateBegin {
            dkg_id: self.current_dkg_id,
            signer_ids: self.dkg_public_shares.keys().cloned().collect(),
            key_ids: vec![],
            public_shares_digest: self.dkg_public_shares_digest,
        };
        let dkg_private_begin_msg = Packet {
            version: WIRE_VERSION,
            sig: dkg_begin.sign(&self.config.message_private_key)?,
            msg: Message::DkgPrivateBegin(dkg_begin),
        };
        self.move_to(State::DkgPrivateGather)?;
        self.dkg_private_start = Some(Instant::now());
        Ok(dkg_private_begin_msg)
    }

    /// Ask signers to compute shares and send DKG end
    pub fn start_dkg_end(&mut self) -> Result<Packet, Error> {
        // only wait for signers that returned DkgPublicShares
        self.dkg_wait_signer_ids = self
            .dkg_private_shares
            .keys()
            .cloned()
            .collect::<HashSet<u32>>();
        info!(
            dkg_id = %self.current_dkg_id,
            "Starting DkgEnd Distribution"
        );

        let dkg_end_begin = DkgEndBegin {
            dkg_id: self.current_dkg_id,
            signer_ids: self.dkg_end_signer_ids(),
            key_ids: vec![],
            private_shares_digest: self.dkg_private_shares_digest,
        };
        let dkg_end_begin_msg = Packet {
            version: WIRE_VERSION,
            sig: dkg_end_begin.sign(&self.config.message_private_key)?,
            msg: Message::DkgEndBegin(dkg_end_begin),
        };
        self.move_to(State::DkgEndGather)?;
        self.dkg_end_start = Some(Instant::now());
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

            // The signers ignore a message with a commitment for a party its sender doesn't own.
            // Accepting it here would let the sender replace another party's commitment.
            for (party_id, _) in &dkg_public_shares.comms {
                if !Aggregator::signer_owns_party(
                    dkg_public_shares.signer_id,
                    *party_id,
                    &self.config.public_keys.signer_key_ids,
                ) {
                    warn!(
                        signer_id = %dkg_public_shares.signer_id,
                        %party_id,
                        "DkgPublicShares rejected: signer doesn't own this party"
                    );
                    return Ok(());
                }
            }

            let have_shares = self
                .dkg_public_shares
                .contains_key(&dkg_public_shares.signer_id);

            if have_shares {
                info!(signer_id = %dkg_public_shares.signer_id, "received duplicate DkgPublicShares");
                return Ok(());
            }

            // The signers ignore a message whose key exchange proof is bad, so accepting it would
            // leave them all waiting for it
            if !dkg_public_shares.kex_verify() {
                warn!(
                    signer_id = %dkg_public_shares.signer_id,
                    "DkgPublicShares rejected: bad kex_proof"
                );
                return Ok(());
            }

            // A party has one polynomial commitment.  A message that names a party twice is
            // refused whole, as the sender has not said which commitment is the party's.
            let mut party_ids = HashSet::new();
            for (party_id, _) in &dkg_public_shares.comms {
                if !party_ids.insert(*party_id) {
                    warn!(
                        signer_id = %dkg_public_shares.signer_id,
                        %party_id,
                        "DkgPublicShares rejected: more than one commitment for a party"
                    );
                    return Ok(());
                }
            }

            let waiting = self
                .dkg_wait_signer_ids
                .remove(&dkg_public_shares.signer_id);

            if waiting {
                self.dkg_public_shares
                    .insert(dkg_public_shares.signer_id, dkg_public_shares.clone());
                debug!(
                    dkg_id = %dkg_public_shares.dkg_id,
                    signer_id = %dkg_public_shares.signer_id,
                    "DkgPublicShares received"
                );
            } else {
                warn!(
                    dkg_id = %dkg_public_shares.dkg_id,
                    signer_id = %dkg_public_shares.signer_id,
                    "Got DkgPublicShares from signer who we weren't waiting on"
                );
            }
        }

        if self.dkg_wait_signer_ids.is_empty() {
            self.public_shares_gathered()?;
        }
        Ok(())
    }

    fn public_shares_gathered(&mut self) -> Result<(), Error> {
        self.move_to(State::DkgPublicSharesDoneDistribute)?;
        Ok(())
    }

    /// Notify signers that all public shares have been received
    pub fn send_public_shares_done(&mut self) -> Result<Packet, Error> {
        let signer_ids: Vec<u32> = self.dkg_public_shares.keys().cloned().collect();
        self.dkg_wait_signer_ids = signer_ids.iter().cloned().collect();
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
        self.dkg_public_start = Some(Instant::now());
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
            self.dkg_wait_signer_ids.remove(&ack.signer_id);
            debug!(
                dkg_id = %ack.dkg_id,
                signer_id = %ack.signer_id,
                "DkgPublicSharesDoneAck received"
            );
        }
        if self.dkg_wait_signer_ids.is_empty() {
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

            // Go on without this sender after the timeout, if there are enough others
            if let Some(refused) = private_shares_refusal::<Aggregator>(
                dkg_private_shares,
                &self.config.public_keys.signer_key_ids,
            ) {
                warn!(
                    signer_id = %dkg_private_shares.signer_id,
                    "DkgPrivateShares rejected: {refused}"
                );
                return Ok(());
            }

            let waiting = self
                .dkg_wait_signer_ids
                .remove(&dkg_private_shares.signer_id);

            if waiting {
                self.dkg_private_shares
                    .insert(dkg_private_shares.signer_id, dkg_private_shares.clone());
                info!(
                    dkg_id = %dkg_private_shares.dkg_id,
                    signer_id = %dkg_private_shares.signer_id,
                    "DkgPrivateShares received"
                );
            } else {
                warn!(
                    dkg_id = %dkg_private_shares.dkg_id,
                    signer_id = %dkg_private_shares.signer_id,
                    "Got DkgPrivateShares from signer who we weren't waiting on"
                );
            }
        }

        if self.dkg_wait_signer_ids.is_empty() {
            self.private_shares_gathered()?;
        }
        Ok(())
    }

    fn private_shares_gathered(&mut self) -> Result<(), Error> {
        self.move_to(State::DkgPrivateSharesDoneDistribute)?;
        Ok(())
    }

    /// Notify signers that all private shares have been received
    pub fn send_private_shares_done(&mut self) -> Result<Packet, Error> {
        let signer_ids: Vec<u32> = self.dkg_private_shares.keys().cloned().collect();
        self.dkg_wait_signer_ids = signer_ids.iter().cloned().collect();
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
        self.dkg_private_start = Some(Instant::now());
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
            self.dkg_wait_signer_ids.remove(&ack.signer_id);
            debug!(
                dkg_id = %ack.dkg_id,
                signer_id = %ack.signer_id,
                "DkgPrivateSharesDoneAck received"
            );
        }
        if self.dkg_wait_signer_ids.is_empty() {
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
            "DKG Round {}: waiting for Dkg End from signers {:?}",
            self.current_dkg_id, self.dkg_wait_signer_ids
        );
        if let Message::DkgEnd(dkg_end) = &packet.msg {
            if dkg_end.dkg_id != self.current_dkg_id {
                return Err(Error::BadDkgId(dkg_end.dkg_id, self.current_dkg_id));
            }
            if self.dkg_wait_signer_ids.contains(&dkg_end.signer_id) {
                self.dkg_wait_signer_ids.remove(&dkg_end.signer_id);
                self.dkg_end_messages
                    .insert(dkg_end.signer_id, dkg_end.clone());
                debug!(
                    dkg_id = %dkg_end.dkg_id,
                    signer_id = %dkg_end.signer_id,
                    waiting = ?self.dkg_wait_signer_ids,
                    "DkgEnd received"
                );
            } else {
                warn!(
                    dkg_id = %dkg_end.dkg_id,
                    signer_id = %dkg_end.signer_id,
                    "Got DkgEnd from signer who we weren't waiting on"
                );
            }
        }

        let mut reported_failures = HashMap::new();
        // this will be used to report signers who were malicious in this DKG round, as opposed to
        // self.malicious_dkg_signer_ids which contains all DKG signers who were ever malicious
        let mut malicious_signers = HashSet::new();
        let threshold: usize = self
            .config
            .threshold
            .try_into()
            .map_err(Error::TryFromInt)?;
        if self.dkg_wait_signer_ids.is_empty() {
            // if there are any errors, mark signers malicious and retry
            for (signer_id, dkg_end) in &self.dkg_end_messages {
                if let DkgStatus::Failure(dkg_failure) = &dkg_end.status {
                    warn!(%signer_id, ?dkg_failure, "DkgEnd failure");
                    reported_failures.insert(*signer_id, dkg_failure.clone());

                    match dkg_failure {
                        DkgFailure::BadState => {
                            // signer should not be in a bad state so treat as malicious
                            malicious_signers.insert(*signer_id);
                        }
                        DkgFailure::Threshold => {
                            // this shouldn't happen, maybe mark signer malicious?
                        }
                        DkgFailure::BadPublicShares(bad_shares) => {
                            // bad_shares is a set of signer_ids
                            for bad_signer_id in bad_shares {
                                // verify public shares are bad
                                let Some(dkg_public_shares) =
                                    self.dkg_public_shares.get(bad_signer_id)
                                else {
                                    warn!("Signer {signer_id} reported BadPublicShares from {bad_signer_id} but there are no public shares from that signer, mark {signer_id} as malicious");
                                    malicious_signers.insert(*signer_id);
                                    continue;
                                };
                                let mut bad_party_ids = Vec::new();
                                for (party_id, comm) in &dkg_public_shares.comms {
                                    if !check_party_public_shares(
                                        *party_id,
                                        comm,
                                        threshold,
                                        &self.current_dkg_id.to_be_bytes(),
                                    ) {
                                        bad_party_ids.push(party_id);
                                    }
                                }

                                // if none of the shares were bad sender was malicious
                                if bad_party_ids.is_empty() {
                                    warn!("Signer {signer_id} reported BadPublicShares from {bad_signer_id} but the shares were valid, mark {signer_id} as malicious");
                                    malicious_signers.insert(*signer_id);
                                } else {
                                    warn!("Signer {signer_id} reported BadPublicShares from {bad_signer_id}, mark {bad_signer_id} as malicious");
                                    malicious_signers.insert(*bad_signer_id);
                                }
                            }
                        }
                        DkgFailure::BadPrivateShares(bad_shares) => {
                            // bad_shares is a map of signer_id to BadPrivateShare
                            for (bad_signer_id, bad_private_share) in bad_shares {
                                // verify the DH tuple proof first so we know the shared key is correct
                                let Some(signer_key_ids) =
                                    self.config.public_keys.signer_key_ids.get(signer_id)
                                else {
                                    warn!("No key IDs for signer_id {signer_id} DkgEnd");
                                    continue;
                                };
                                let Some(signer_public_shares) =
                                    self.dkg_public_shares.get(signer_id)
                                else {
                                    warn!("Signer {signer_id} reported BadPrivateShares from {bad_signer_id} but there are no public shares from {signer_id}");
                                    continue;
                                };
                                let signer_public_key = signer_public_shares.kex_public_key;

                                let Some(bad_signer_public_shares) =
                                    self.dkg_public_shares.get(bad_signer_id)
                                else {
                                    warn!("Signer {signer_id} reported BadPrivateShares from {bad_signer_id} but there are no public shares from {bad_signer_id}, mark {signer_id} as malicious");
                                    malicious_signers.insert(*signer_id);
                                    continue;
                                };
                                let bad_signer_public_key = bad_signer_public_shares.kex_public_key;

                                let mut is_bad = false;

                                if bad_private_share.tuple_proof.verify(
                                    &signer_public_key,
                                    &bad_signer_public_key,
                                    &bad_private_share.shared_key,
                                ) {
                                    // verify at least one bad private share for one of signer_id's key_ids
                                    let shared_secret =
                                        make_shared_secret_from_key(&bad_private_share.shared_key);

                                    let polys = bad_signer_public_shares
                                        .comms
                                        .iter()
                                        .cloned()
                                        .collect::<HashMap<u32, PolyCommitment>>();
                                    let Some(dkg_private_shares) =
                                        self.dkg_private_shares.get(bad_signer_id)
                                    else {
                                        warn!("Signer {signer_id} reported BadPrivateShare from signer {bad_signer_id} who didn't send public shares, mark {signer_id} as malicious");
                                        malicious_signers.insert(*signer_id);
                                        continue;
                                    };

                                    for (src_party_id, key_shares) in &dkg_private_shares.shares {
                                        let Some(poly) = polys.get(src_party_id) else {
                                            warn!("Signer {signer_id} reported BadPrivateShares from {bad_signer_id} but the private shares from {bad_signer_id} dont have a polynomial for party {src_party_id}");
                                            continue;
                                        };
                                        for key_id in signer_key_ids {
                                            let Some(bytes) = key_shares.get(key_id) else {
                                                warn!("DkgPrivateShares from party_id {src_party_id} did not include a share for key_id {key_id}");
                                                continue;
                                            };
                                            match decrypt(&shared_secret, bytes) {
                                                Ok(plain) => match Scalar::try_from(&plain[..]) {
                                                    Ok(private_eval) => {
                                                        let poly_eval = match compute::poly(
                                                            &compute::id(*key_id),
                                                            &poly.poly,
                                                        ) {
                                                            Ok(p) => p,
                                                            Err(e) => {
                                                                warn!("Failed to evaluate public poly from signer_id {bad_signer_id} to key_id {key_id}: {e:?}");
                                                                is_bad = true;
                                                                break;
                                                            }
                                                        };

                                                        if private_eval * G != poly_eval {
                                                            warn!("Invalid dkg private share from signer_id {bad_signer_id} to key_id {key_id}");

                                                            is_bad = true;
                                                            break;
                                                        }
                                                    }
                                                    Err(e) => {
                                                        warn!("Failed to parse Scalar for dkg private share from signer_id {bad_signer_id} to key_id {key_id}: {e:?}");

                                                        is_bad = true;
                                                        break;
                                                    }
                                                },
                                                Err(e) => {
                                                    warn!("Failed to decrypt dkg private share from signer_id {bad_signer_id} to key_id {key_id}: {e:?}");
                                                    is_bad = true;
                                                    break;
                                                }
                                            }
                                        }
                                    }
                                } else {
                                    warn!("TupleProof failed to verify, mark {signer_id} as malicious");
                                    is_bad = false;
                                }

                                // if tuple proof failed or none of the shares were bad sender was malicious
                                if !is_bad {
                                    warn!("Signer {signer_id} reported BadPrivateShare from {bad_signer_id} but the shares were valid, mark {signer_id} as malicious");
                                    malicious_signers.insert(*signer_id);
                                } else {
                                    warn!("Signer {signer_id} reported BadPrivateShare from {bad_signer_id}, mark {bad_signer_id} as malicious");
                                    malicious_signers.insert(*bad_signer_id);
                                }
                            }
                        }
                        DkgFailure::MissingPublicShares(_) => {
                            // this shouldn't happen, maybe mark signer malicious?
                        }
                        DkgFailure::MissingPrivateShares(_) => {
                            // this shouldn't happen, maybe mark signer malicious?
                        }
                        DkgFailure::PrivateSharesDigestMismatch => {
                            // The signer refused a DkgEndBegin whose echoed private shares digest
                            // differed from its own view.  We abort before sending DkgEndBegin on
                            // any ack mismatch, so this points at our own state, not at the
                            // signer; do not mark it malicious.
                        }
                    }
                }
            }

            for id in &malicious_signers {
                self.malicious_dkg_signer_ids.insert(*id);
            }

            if reported_failures.is_empty() {
                debug!("no dkg failures");
                self.dkg_end_gathered()?;
            } else {
                // TODO: see if we have sufficient non-malicious signers to continue
                warn!("got dkg failures");
                return Err(Error::DkgFailure {
                    reported_failures,
                    malicious_signers,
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
                error!(
                    signer_id = %signer_id,
                    "No DkgPublicShares from signer who sent DkgPrivateShares"
                );
                return Err(Error::NoPublicSharesForSigner(*signer_id));
            };
            party_polynomials.extend(dkg_public_shares.comms.iter().cloned());
        }

        // Final sanity check on the polynomial commitments, done by `KeyState::from_dkg_round`
        // before the key is accepted
        let key = KeyState::from_dkg_round(
            &self.config,
            self.current_dkg_id,
            party_polynomials,
            signer_ids.into_iter().collect(),
        )?;

        info!("Aggregate public key: {}", key.aggregate_public_key);
        self.key = Some(key);
        // signing rounds are counted per key
        self.current_sign_id = 0;
        self.current_sign_iter_id = 0;
        self.move_to(State::Idle)
    }

    fn request_nonces(&mut self, signature_type: SignatureType) -> Result<Packet, Error> {
        self.message_nonces.clear();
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
        self.move_to(State::NonceGather(signature_type))?;
        self.nonce_start = Some(Instant::now());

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

            if self
                .malicious_signer_ids
                .contains(&nonce_response.signer_id)
            {
                warn!(
                    sign_id = %nonce_response.sign_id,
                    sign_iter_id = %nonce_response.sign_iter_id,
                    signer_id = %nonce_response.signer_id,
                    "Ignoring NonceResponse from a signer marked as malicious"
                );
                // Ignored, not an error.  This signer was marked when a signing round timed out
                // waiting for its signature share, or when its signature shares were not for its
                // own keys and parties, and it stays out of every round after that.
                // The round goes on with the other signers.
                return Ok(());
            }

            let nonce_info = self
                .message_nonces
                .entry(nonce_response.message.clone())
                .or_default();

            let have_nonces = nonce_info
                .public_nonces
                .contains_key(&nonce_response.signer_id);

            if have_nonces {
                info!(signer_id = %nonce_response.signer_id, "Received duplicate NonceResponse");
                return Ok(());
            }

            nonce_info
                .public_nonces
                .insert(nonce_response.signer_id, nonce_response.clone());

            // ignore the passed key_ids
            for key_id in signer_key_ids {
                nonce_info.nonce_recv_key_ids.insert(*key_id);
            }

            nonce_info
                .sign_wait_signer_ids
                .insert(nonce_response.signer_id);
            // Because of entry call, it is safe to unwrap here
            info!(
                sign_id = %nonce_response.sign_id,
                sign_iter_id = %nonce_response.sign_iter_id,
                signer_id = %nonce_response.signer_id,
                recv_keys = %nonce_info.nonce_recv_key_ids.len(),
                threshold = %self.config.threshold,
                "Received NonceResponse"
            );
            if nonce_info.nonce_recv_key_ids.len() >= self.config.sign_threshold as usize {
                // We have a winning message!
                self.message.clone_from(&nonce_response.message);
                let aggregate_nonce = self.compute_aggregate_nonce()?;
                info!("Aggregate nonce: {aggregate_nonce}");

                self.move_to(State::SigShareRequest(signature_type))?;
            }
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
            .message_nonces
            .get(&self.message)
            .ok_or(Error::MissingMessageNonceInfo)?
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
        self.move_to(State::SigShareGather(signature_type))?;
        self.sign_start = Some(Instant::now());

        Ok(sig_share_request_msg)
    }

    fn gather_sig_shares(
        &mut self,
        packet: &Packet,
        signature_type: SignatureType,
    ) -> Result<(), Error> {
        let Message::SignatureShareResponse(sig_share_response) = &packet.msg else {
            return Ok(());
        };

        let Some(response_info) = self.message_nonces.get_mut(&self.message) else {
            warn!(
                "Sign round {} SignatureShareResponse for round {} from signer {} no message nonces entry",
                self.current_sign_id, sig_share_response.sign_id, sig_share_response.signer_id,
            );
            return Ok(());
        };

        let waiting = response_info
            .sign_wait_signer_ids
            .contains(&sig_share_response.signer_id);

        if !waiting {
            warn!(
                "Sign round {} SignatureShareResponse for round {} from signer {} not in the wait list",
                self.current_sign_id, sig_share_response.sign_id, sig_share_response.signer_id,
            );
            return Ok(());
        }

        let key_dkg_id = self
            .key
            .as_ref()
            .ok_or(Error::MissingAggregatePublicKey)?
            .dkg_id;
        // A late share, e.g. from before a retry, must not take the place of the signer's real one,
        // nor end the round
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

        // we were waiting on you, and you sent a packet for this sign round, so we won't take
        // another packet from you.  If the checks below refuse the packet, its sender is marked as
        // malicious, so that the next iteration leaves it out: the timeout can't, because it
        // marks the signers still on the wait list.  An honest signer passes them at every
        // coordinator, as they use only its own messages and the configuration.
        response_info
            .sign_wait_signer_ids
            .remove(&sig_share_response.signer_id);

        // check that the signer_id exists in the config
        let signer_public_keys = &self.config.public_keys.signers;
        if !signer_public_keys.contains_key(&sig_share_response.signer_id) {
            warn!(signer_id = %sig_share_response.signer_id, "No public key in config");
            return Err(Error::MissingPublicKeyForSigner(
                sig_share_response.signer_id,
            ));
        };

        // check that the signer is one the key was built over
        if !self
            .key
            .as_ref()
            .ok_or(Error::MissingAggregatePublicKey)?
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
            return Err(Error::MissingKeyIDsForSigner(sig_share_response.signer_id));
        };

        let mut sig_share_response_key_ids = HashSet::new();
        for sig_share in &sig_share_response.signature_shares {
            for key_id in &sig_share.key_ids {
                sig_share_response_key_ids.insert(*key_id);
            }
        }

        if *signer_key_ids != sig_share_response_key_ids {
            warn!(signer_id = %sig_share_response.signer_id, "SignatureShareResponse key_ids didn't match config, mark signer as malicious");
            self.malicious_signer_ids
                .insert(sig_share_response.signer_id);
            return Err(Error::BadKeyIDsForSigner(sig_share_response.signer_id));
        }

        let nonce_response = response_info
            .public_nonces
            .get(&sig_share_response.signer_id);
        if !shares_are_for_nonces::<Aggregator>(nonce_response, sig_share_response) {
            warn!(signer_id = %sig_share_response.signer_id, "SignatureShareResponse shares are not for the signer's parties, mark signer as malicious");
            self.malicious_signer_ids
                .insert(sig_share_response.signer_id);
            return Err(Error::BadKeyIDsForSigner(sig_share_response.signer_id));
        }

        let have_shares = self
            .signature_shares
            .contains_key(&sig_share_response.signer_id);

        if have_shares {
            info!(signer_id = %sig_share_response.signer_id, "received duplicate SignatureShareResponse");
            // XXX should this be an error?  We should have already removed signer from wait set
            return Ok(());
        }

        self.signature_shares.insert(
            sig_share_response.signer_id,
            sig_share_response.signature_shares.clone(),
        );

        for sig_share in &sig_share_response.signature_shares {
            for key_id in &sig_share.key_ids {
                response_info.sign_recv_key_ids.insert(*key_id);
            }
        }

        debug!(
            "Sign round {} SignatureShareResponse for round {} from signer {} ({}/{} key_ids). Waiting on {:?}",
            self.current_sign_id,
            sig_share_response.sign_id,
            sig_share_response.signer_id,
            response_info.sign_recv_key_ids.len(),
            response_info.nonce_recv_key_ids.len(),
            response_info.sign_wait_signer_ids
        );

        let message_nonce = self
            .message_nonces
            .get(&self.message)
            .ok_or(Error::MissingMessageNonceInfo)?;
        if message_nonce.sign_wait_signer_ids.is_empty() {
            // A signer whose response was refused has no shares here, and the others made theirs
            // for a set that includes it.  That fault has been reported, so wait for the retry.
            if let Some(signer_id) = message_nonce
                .public_nonces
                .keys()
                .find(|signer_id| !self.signature_shares.contains_key(*signer_id))
            {
                warn!(sign_id = %self.current_sign_id, %signer_id, "Have nonces but no signature shares from signer, not aggregating");
                return Ok(());
            }

            // Calculate the aggregate signature.  If a share does not verify, the aggregator names
            // its party and nobody is marked: the signers made their shares for the signing set
            // of the coordinator whose request they answered, and if this one is following that
            // round with another set, honest shares don't verify here.
            let nonce_responses = message_nonce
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

            let shares = message_nonce
                .public_nonces
                .keys()
                .filter_map(|signer_id| self.signature_shares.get(signer_id))
                .flatten()
                .cloned()
                .collect::<Vec<SignatureShare>>();

            debug!(
                "aggregator.sign({}, {:?}, {:?}, {})",
                bs58::encode(&self.message).into_string(),
                nonces.len(),
                shares.len(),
                self.signing_key()?.party_polynomials.len(),
            );

            let party_polynomials = self.signing_key()?.party_polynomials.clone();
            self.aggregator.init(&party_polynomials)?;

            if let SignatureType::Taproot(merkle_root) = signature_type {
                let schnorr_proof = self.aggregator.sign_taproot(
                    &self.message,
                    &nonces,
                    &shares,
                    &key_ids,
                    merkle_root,
                )?;
                debug!("SchnorrProof ({}, {})", schnorr_proof.r, schnorr_proof.s);
                self.schnorr_proof = Some(schnorr_proof);
            } else if let SignatureType::Schnorr = signature_type {
                let schnorr_proof =
                    self.aggregator
                        .sign_schnorr(&self.message, &nonces, &shares, &key_ids)?;
                debug!("SchnorrProof ({}, {})", schnorr_proof.r, schnorr_proof.s);
                self.schnorr_proof = Some(schnorr_proof);
            } else {
                let signature = self
                    .aggregator
                    .sign(&self.message, &nonces, &shares, &key_ids)?;
                debug!("Signature ({}, {})", signature.R, signature.z);
                self.signature = Some(signature);
            }

            self.move_to(State::Idle)?;
        }
        Ok(())
    }

    #[allow(non_snake_case)]
    fn compute_aggregate_nonce(&self) -> Result<Point, Error> {
        let public_nonces = self
            .message_nonces
            .get(&self.message)
            .cloned()
            .unwrap_or_default()
            .public_nonces;
        let party_ids = public_nonces
            .values()
            .flat_map(|pn| Aggregator::nonce_party_ids(pn.signer_id, &pn.key_ids))
            .collect::<Vec<u32>>();
        let nonces = public_nonces
            .values()
            .cloned()
            .flat_map(|pn| pn.nonces)
            .collect::<Vec<PublicNonce>>();

        let group_key = self.signing_key()?.aggregate_public_key;
        let (_, aggregate_nonce) =
            compute::intermediate(&self.message, group_key, &party_ids, &nonces)?;

        Ok(aggregate_nonce)
    }

    fn compute_num_key_ids<'a, I>(&self, signer_ids: I) -> Result<u32, Error>
    where
        I: Iterator<Item = &'a u32>,
    {
        signer_ids
            .map(
                |signer_id| match self.config.public_keys.signer_key_ids.get(signer_id) {
                    Some(key_ids) => key_ids.len(),
                    None => {
                        error!("No key_ids for signer {signer_id}");
                        0usize
                    }
                },
            )
            .sum::<usize>()
            .try_into()
            .map_err(Error::TryFromInt)
    }

    fn compute_dkg_public_size(&self) -> Result<u32, Error> {
        self.compute_num_key_ids(self.dkg_public_shares.keys())
    }

    fn compute_dkg_private_size(&self) -> Result<u32, Error> {
        self.compute_num_key_ids(self.dkg_private_shares.keys())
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
            State::NonceRequest(signature_type) => {
                prev_state == &State::Idle
                    || prev_state == &State::DkgEndGather
                    || prev_state == &State::SigShareGather(*signature_type)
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
            message_nonces: Default::default(),
            signature_shares: Default::default(),
            signature: None,
            schnorr_proof: None,
            message: Default::default(),
            dkg_wait_signer_ids: Default::default(),
            state: State::Idle,
            dkg_public_start: None,
            dkg_private_start: None,
            dkg_end_start: None,
            nonce_start: None,
            sign_start: None,
            malicious_signer_ids: Default::default(),
            malicious_dkg_signer_ids: Default::default(),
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
            message_nonces: state.message_nonces.clone(),
            signature_shares: state.signature_shares.clone(),
            signature: state.signature.clone(),
            schnorr_proof: state.schnorr_proof.clone(),
            message: state.message.clone(),
            dkg_wait_signer_ids: state.dkg_wait_signer_ids.clone(),
            state: state.state.clone(),
            dkg_public_start: state.dkg_public_start,
            dkg_private_start: state.dkg_private_start,
            dkg_end_start: state.dkg_end_start,
            nonce_start: state.nonce_start,
            sign_start: state.sign_start,
            malicious_signer_ids: state.malicious_signer_ids.clone(),
            malicious_dkg_signer_ids: state.malicious_dkg_signer_ids.clone(),
            coordinator_public_key: state.coordinator_public_key,
        }
    }

    fn save(&self) -> SavedState {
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
            message_nonces: self.message_nonces.clone(),
            signature_shares: self.signature_shares.clone(),
            signature: self.signature.clone(),
            schnorr_proof: self.schnorr_proof.clone(),
            message: self.message.clone(),
            dkg_wait_signer_ids: self.dkg_wait_signer_ids.clone(),
            state: self.state.clone(),
            dkg_public_start: self.dkg_public_start,
            dkg_private_start: self.dkg_private_start,
            dkg_end_start: self.dkg_end_start,
            nonce_start: self.nonce_start,
            sign_start: self.sign_start,
            malicious_signer_ids: self.malicious_signer_ids.clone(),
            malicious_dkg_signer_ids: self.malicious_dkg_signer_ids.clone(),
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

    /// Start a DKG round, with an optional `dkg_id`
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

    /// Process the timeouts, and if none of them fire then process the passed packet
    /// If a timeout does fire, then the coordinator state has changed; this means the
    /// packet is now stale and must be dropped
    fn process(
        &mut self,
        packet: &Packet,
    ) -> Result<(Option<Packet>, Option<OperationResult>), Error> {
        let (outbound_packet, operation_result) = self.process_timeout()?;
        if outbound_packet.is_some() || operation_result.is_some() {
            return Ok((outbound_packet, operation_result));
        }

        self.process_message(packet)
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
            sign_iter_id: 1,
        };
        self.begin_signing_round(message, signature_type, round)
    }

    // Reset round state; the key is kept
    fn reset(&mut self) {
        self.state = State::Idle;
        self.clear_dkg_round();
        self.message_nonces.clear();
        self.signature_shares.clear();
        self.nonce_start = None;
        self.sign_start = None;
    }
}

#[cfg(test)]
/// Test module for coordinator functionality
pub mod test {
    use super::*;
    use crate::errors::AggregatorError;

    /// Time out every coordinator's current stage immediately, and return what the first one
    /// produced.
    ///
    /// The timeouts are switched on only for this one call.  The tests configure none, so a stage
    /// they expect to complete can't time out however long the signers take (#256).
    fn force_timeout<Aggregator: AggregatorTrait>(
        coordinators: &mut [FireCoordinator<Aggregator>],
    ) -> (Option<Packet>, Option<OperationResult>) {
        let mut results = Vec::new();
        for coordinator in coordinators.iter_mut() {
            let config = coordinator.config.clone();
            coordinator.config.dkg_public_timeout = Some(Duration::ZERO);
            coordinator.config.dkg_private_timeout = Some(Duration::ZERO);
            coordinator.config.dkg_end_timeout = Some(Duration::ZERO);
            coordinator.config.nonce_timeout = Some(Duration::ZERO);
            coordinator.config.sign_timeout = Some(Duration::ZERO);
            results.push(coordinator.process_timeout().unwrap());
            coordinator.config = config;
        }
        results.swap_remove(0)
    }
    /// FIRE has always validated the commitments here, but nothing asserted it, so the check
    /// could have been refactored away silently. Twin of the FROST test added alongside it.
    fn dkg_end_gathered_rejects_bad_public_shares<
        Aggregator: AggregatorTrait,
        SignerType: SignerTrait,
    >() {
        let (mut coordinators, _) = run_dkg::<FireCoordinator<Aggregator>, SignerType>(5, 2);
        let coordinator = coordinators.first_mut().unwrap();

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

    /// The coordinator refused signer 1's `DkgPublicShares` and is still waiting for signer 1, as
    /// it would be if signer 1 had sent nothing.
    fn refused_and_waiting<Aggregator: AggregatorTrait>(
        (coordinator, results): (FireCoordinator<Aggregator>, Vec<OperationResult>),
    ) {
        assert!(results.is_empty(), "{results:?}");
        assert_eq!(coordinator.get_state(), State::DkgPublicGather);
        assert_eq!(coordinator.dkg_wait_signer_ids, HashSet::from([1]));
        assert_eq!(coordinator.dkg_public_shares.len(), 4);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn public_shares_naming_a_party_twice_v1() {
        refused_and_waiting(
            crate::state_machine::coordinator::test::public_shares_naming_a_party_twice::<
                FireCoordinator<v1::Aggregator>,
                v1::Signer,
            >(),
        );
    }

    #[test]
    fn public_shares_naming_a_party_twice_v2() {
        refused_and_waiting(
            crate::state_machine::coordinator::test::public_shares_naming_a_party_twice::<
                FireCoordinator<v2::Aggregator>,
                v2::Signer,
            >(),
        );
    }

    /// The key the coordinator reports is the key its aggregator checks signature shares
    /// against: both come from the held key's `party_polynomials`, which has one commitment for
    /// each party.
    fn reported_key_is_the_aggregators_key<Aggregator: AggregatorTrait, SignerType: SignerTrait>() {
        let (mut coordinators, _) = run_dkg::<FireCoordinator<Aggregator>, SignerType>(5, 2);
        let coordinator = coordinators.first_mut().unwrap();
        let assert_key_matches = |coordinator: &FireCoordinator<Aggregator>| {
            let key = coordinator.get_key().unwrap();
            let aggregators_key = key
                .party_polynomials
                .values()
                .fold(Point::default(), |s, comm| s + comm.poly[0]);
            assert_eq!(key.aggregate_public_key, aggregators_key);
        };

        // After an ordinary round
        assert_key_matches(coordinator);

        // And when the stored public shares hold a second valid commitment for one party.  The
        // coordinators refuse such a message at receipt, so it is put there by hand.  No key is
        // made from it, and the held one stays.
        let held = coordinator.get_key().cloned();
        let mut rng = OsRng;
        let (signer_id, party_id) = {
            let (signer_id, shares) = coordinator.dkg_public_shares.iter().next().unwrap();
            (*signer_id, shares.comms[0].0)
        };
        let poly = crate::vss::VSS::random_poly(coordinator.config.threshold - 1, &mut rng);
        let second = PolyCommitment {
            id: ID::new(
                &crate::compute::id(party_id),
                &poly.data()[0],
                &coordinator.current_dkg_id.to_be_bytes(),
                &mut rng,
            ),
            poly: poly
                .data()
                .iter()
                .map(|a| a * crate::curve::point::G)
                .collect(),
        };
        coordinator
            .dkg_public_shares
            .get_mut(&signer_id)
            .unwrap()
            .comms
            .push((party_id, second));
        let result = coordinator.dkg_end_gathered();
        assert!(matches!(result, Err(Error::DuplicatePartyId)), "{result:?}");
        assert_eq!(coordinator.get_key().cloned(), held);
        assert_key_matches(coordinator);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn reported_key_is_the_aggregators_key_v1() {
        reported_key_is_the_aggregators_key::<v1::Aggregator, v1::Signer>();
    }

    #[test]
    fn reported_key_is_the_aggregators_key_v2() {
        reported_key_is_the_aggregators_key::<v2::Aggregator, v2::Signer>();
    }

    /// The signers refuse a proof of knowledge copied from another party, and the coordinator
    /// agrees with them: it blames the copier, not the signers that reported it.
    fn copied_proof_of_knowledge<Aggregator: AggregatorTrait, SignerType: SignerTrait>() {
        let (coordinator, results) =
            crate::state_machine::coordinator::test::run_dkg_with_copied_proof::<
                FireCoordinator<Aggregator>,
                SignerType,
            >();
        let [OperationResult::DkgError(DkgError::DkgEndFailure {
            reported_failures,
            malicious_signers,
        })] = results.as_slice()
        else {
            panic!("expected DkgEndFailure, got {results:?}");
        };
        assert_eq!(*malicious_signers, HashSet::from([1]));
        assert_eq!(reported_failures.len(), 5);
        for failure in reported_failures.values() {
            assert!(
                matches!(failure, DkgFailure::BadPublicShares(ids) if *ids == HashSet::from([1])),
                "{failure:?}"
            );
        }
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

    #[cfg(feature = "with_v1")]
    use crate::v1;
    use crate::{
        curve::{point::Point, scalar::Scalar},
        net::{
            DkgBegin, DkgFailure, DkgPrivateShares, DkgPublicShares, Message, NonceRequest, Packet,
            SignatureShareResponse, SignatureType, WIRE_VERSION,
        },
        schnorr::{self, ID},
        state_machine::{
            coordinator::{
                fire::Coordinator as FireCoordinator,
                test::{
                    another_version_is_refused, bad_message_private_key,
                    bad_signature_share_request, btc_sign_verify, check_signature_shares,
                    coordinator_state_machine, empty_private_shares, empty_public_shares,
                    end_begin_digest_mismatch, equal_after_save_load, equivocating_private_shares,
                    equivocating_public_shares, feedback_messages, feedback_mutated_messages,
                    gen_nonces, invalid_nonce, new_coordinator, private_begin_digest_mismatch,
                    run_dkg, run_dkg_sign, setup, sign_request_with_wrong_key_ids, start_dkg_round,
                    start_signing_round, verify_packet_sigs,
                },
                Config, Coordinator as CoordinatorTrait, State,
            },
            signer::Signer,
            DkgError, OperationResult, SignError,
        },
        traits::{Aggregator as AggregatorTrait, Signer as SignerTrait},
        v2,
    };
    use hashbrown::HashMap;
    use rand_core::OsRng;
    use std::{slice::from_ref, time::Duration};

    /// A second DKG that leaves out a signer who finished the first one: the key must be computed
    /// without that signer, whose DkgEnd from the first round says nothing about this one.
    fn repeated_dkg_drops_absent_signer<Aggregator: AggregatorTrait, SignerType: SignerTrait>() {
        let (mut coordinators, mut signers) =
            run_dkg::<FireCoordinator<Aggregator>, SignerType>(10, 2);
        coordinators.truncate(1);
        let absent: u32 = 9;

        let begin = coordinators[0].start_dkg_round(None).unwrap();
        let (outbound, _) = feedback_messages(&mut coordinators, &mut signers, &[begin]);
        let (outbound, _) = feedback_messages(&mut coordinators, &mut signers, &outbound);
        assert!(matches!(outbound[0].msg, Message::DkgPrivateBegin(_)));

        // The absent signer sends public shares, and then nothing more
        let mut signers: Vec<_> = signers
            .into_iter()
            .filter(|signer| signer.signer_id != absent)
            .collect();
        let (outbound, results) = feedback_messages(&mut coordinators, &mut signers, &outbound);
        assert!(outbound.is_empty() && results.is_empty());
        assert_eq!(coordinators[0].state, State::DkgPrivateGather);

        // The timeout is switched on only for this one call, so nothing depends on signer speed
        coordinators[0].config.dkg_private_timeout = Some(Duration::ZERO);
        let (done, result) = coordinators[0].process_timeout().unwrap();
        coordinators[0].config.dkg_private_timeout = None;
        assert!(result.is_none(), "{result:?}");
        let done = done.expect("dkg_threshold is met without the absent signer");

        let (outbound, results) = feedback_messages(&mut coordinators, &mut signers, &[done]);
        assert!(results.is_empty(), "{results:?}");
        let (_, results) = feedback_messages(&mut coordinators, &mut signers, &outbound);
        assert!(
            matches!(results.as_slice(), [OperationResult::Dkg(_)]),
            "{results:?}"
        );
        crate::state_machine::coordinator::test::run_sign(
            &mut coordinators,
            &mut signers,
            b"without the absent signer",
            SignatureType::Frost,
        );
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn repeated_dkg_drops_absent_signer_v1() {
        repeated_dkg_drops_absent_signer::<v1::Aggregator, v1::Signer>();
    }

    #[test]
    fn repeated_dkg_drops_absent_signer_v2() {
        repeated_dkg_drops_absent_signer::<v2::Aggregator, v2::Signer>();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn repeated_dkg_v1() {
        crate::state_machine::coordinator::test::repeated_dkg::<
            FireCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn repeated_dkg_v2() {
        crate::state_machine::coordinator::test::repeated_dkg::<
            FireCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn new_coordinator_v1() {
        new_coordinator::<FireCoordinator<v1::Aggregator>>();
    }

    #[test]
    fn new_coordinator_v2() {
        new_coordinator::<FireCoordinator<v2::Aggregator>>();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn equal_after_save_load_v1() {
        equal_after_save_load::<FireCoordinator<v1::Aggregator>, v1::Signer>(2, 2);
    }

    #[test]
    fn equal_after_save_load_v2() {
        equal_after_save_load::<FireCoordinator<v2::Aggregator>, v2::Signer>(2, 2);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn coordinator_state_machine_v1() {
        coordinator_state_machine::<FireCoordinator<v1::Aggregator>>();
    }

    #[test]
    fn coordinator_state_machine_v2() {
        coordinator_state_machine::<FireCoordinator<v2::Aggregator>>();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn start_dkg_round_v1() {
        start_dkg_round::<FireCoordinator<v1::Aggregator>>(None);
        start_dkg_round::<FireCoordinator<v1::Aggregator>>(Some(12345u64));
    }

    #[test]
    fn start_dkg_round_v2() {
        start_dkg_round::<FireCoordinator<v2::Aggregator>>(None);
        start_dkg_round::<FireCoordinator<v2::Aggregator>>(Some(12345u64));
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn installed_key_signs_v1() {
        crate::state_machine::coordinator::test::installed_key_signs::<
            FireCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn installed_key_signs_v2() {
        crate::state_machine::coordinator::test::installed_key_signs::<
            FireCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn installed_polynomials_are_checked_v1() {
        crate::state_machine::coordinator::test::installed_polynomials_are_checked::<
            FireCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn installed_polynomials_are_checked_v2() {
        crate::state_machine::coordinator::test::installed_polynomials_are_checked::<
            FireCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn start_signing_round_v1() {
        start_signing_round::<FireCoordinator<v1::Aggregator>>(None);
        start_signing_round::<FireCoordinator<v1::Aggregator>>(Some(12345u64));
    }

    #[test]
    fn start_signing_round_v2() {
        start_signing_round::<FireCoordinator<v2::Aggregator>>(None);
        start_signing_round::<FireCoordinator<v2::Aggregator>>(Some(12345u64));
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
        let (coordinators, _) = setup::<FireCoordinator<Aggregator>, Signer>(2, 1);
        let mut coordinator: FireCoordinator<Aggregator> = coordinators[0].clone();
        // The commitments below are for party 0.  In v1 a party is a key, so signer 0 must own it.
        coordinator
            .config
            .public_keys
            .signer_key_ids
            .insert(0, HashSet::from([0]));

        coordinator.state = State::DkgPublicGather;
        let comms = vec![(
            0,
            PolyCommitment {
                id: ID::new(&Scalar::new(), &Scalar::new(), &ctx, &mut rng),
                poly: vec![],
            },
        )];
        let kex_private_key = Scalar::random(&mut rng);
        let kex_proof = DkgPublicShares::kex_prove(0, 0, &comms, &kex_private_key, &mut rng);
        let public_shares = DkgPublicShares {
            dkg_id: 0,
            signer_id: 0,
            comms: comms.clone(),
            kex_public_key: Point::from(kex_private_key),
            kex_proof: kex_proof.clone(),
        };
        let packet = Packet {
            version: WIRE_VERSION,
            msg: Message::DkgPublicShares(public_shares.clone()),
            sig: Default::default(),
        };

        // check that shares are ignored if not waiting on that signer
        coordinator.dkg_wait_signer_ids.insert(1);
        coordinator.gather_public_shares(&packet).unwrap();
        assert_eq!(0, coordinator.dkg_public_shares.len());

        coordinator.dkg_wait_signer_ids.insert(0);
        coordinator.gather_public_shares(&packet).unwrap();
        assert_eq!(1, coordinator.dkg_public_shares.len());

        // check that a duplicate public share is ignored even if the state machine is tricked into waiting on it
        let dup_public_shares = DkgPublicShares {
            dkg_id: 0,
            signer_id: 0,
            comms: comms.clone(),
            kex_public_key: Point::from(kex_private_key),
            kex_proof: kex_proof.clone(),
        };
        let dup_packet = Packet {
            version: WIRE_VERSION,
            msg: Message::DkgPublicShares(dup_public_shares.clone()),
            sig: Default::default(),
        };

        coordinator.dkg_wait_signer_ids.insert(0);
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
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn commitment_for_another_signers_party_v1() {
        refused_and_waiting(
            crate::state_machine::coordinator::test::commitment_for_another_signers_party::<
                FireCoordinator<v1::Aggregator>,
                v1::Signer,
            >(),
        );
    }

    #[test]
    fn commitment_for_another_signers_party_v2() {
        refused_and_waiting(
            crate::state_machine::coordinator::test::commitment_for_another_signers_party::<
                FireCoordinator<v2::Aggregator>,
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
        let (coordinators, _) = setup::<FireCoordinator<Aggregator>, Signer>(2, 1);
        let mut coordinator: FireCoordinator<Aggregator> = coordinators[0].clone();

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

        // check that shares are ignored if not waiting on that signer
        coordinator.dkg_wait_signer_ids.insert(1);
        coordinator.gather_private_shares(&packet).unwrap();
        assert_eq!(0, coordinator.dkg_private_shares.len());

        coordinator.dkg_wait_signer_ids.insert(0);
        coordinator.gather_private_shares(&packet).unwrap();
        assert_eq!(1, coordinator.dkg_private_shares.len());

        // check that a duplicate private share is ignored even if the state machine is tricked into waiting for it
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
        coordinator.dkg_wait_signer_ids.insert(0);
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
        let (coordinators, _) = setup::<FireCoordinator<Aggregator>, Signer>(2, 1);
        let mut coordinator: FireCoordinator<Aggregator> = coordinators[0].clone();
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
        assert_eq!(1, coordinator.message_nonces[&message].public_nonces.len());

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
        assert_eq!(1, coordinator.message_nonces[&message].public_nonces.len());
        assert_eq!(
            nonce_response,
            coordinator.message_nonces[&message]
                .public_nonces
                .iter()
                .next()
                .unwrap()
                .1
                .clone()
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
        let (coordinators, _) = setup::<FireCoordinator<Aggregator>, Signer>(2, 1);
        let mut coordinator = coordinators[0].clone();
        let signature_type = SignatureType::Frost;

        coordinator.state = State::SigShareGather(signature_type);
        // A key from round 0 over every signer, so the participation check passes
        coordinator.key = Some(KeyState {
            dkg_id: 0,
            aggregate_public_key: Point::from(Scalar::random(&mut rng)),
            party_polynomials: Default::default(),
            signer_ids: (0..coordinator.config.num_signers).collect(),
        });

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

        // check that a signature share is ignored due to not being on the wait list
        coordinator
            .gather_sig_shares(&packet, signature_type)
            .unwrap();
        assert_eq!(0, coordinator.signature_shares.len());

        // add the signer to the wait list, with its nonce, then verify that the signature share
        // is accepted.  Signer 1 stays on the list, so that nothing is aggregated yet.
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
        let response_info = coordinator
            .message_nonces
            .entry(coordinator.message.clone())
            .or_default();
        response_info.public_nonces.insert(0, nonce_response);
        response_info.sign_wait_signer_ids.extend([0, 1]);

        coordinator
            .gather_sig_shares(&packet, signature_type)
            .unwrap();
        assert_eq!(1, coordinator.signature_shares.len());

        // check that a duplicate signature share is ignored even if on the wait list
        let response_info = coordinator
            .message_nonces
            .entry(coordinator.message.clone())
            .or_default();
        response_info.sign_wait_signer_ids.insert(0);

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
        let mut coordinator = FireCoordinator::<Aggregator>::new(config);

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
        let mut coordinator = FireCoordinator::<Aggregator>::new(config);

        coordinator.state = State::DkgPrivateDistribute; // Must be in this state before calling start private shares

        let message = coordinator.start_private_shares().unwrap();
        assert!(matches!(message.msg, Message::DkgPrivateBegin(_)));
        assert_eq!(coordinator.get_state(), State::DkgPrivateGather);
        assert_eq!(coordinator.current_dkg_id, 0);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn run_dkg_sign_v1() {
        for _ in 0..4 {
            run_dkg_sign::<FireCoordinator<v1::Aggregator>, v1::Signer>(5, 2);
        }
    }

    #[test]
    fn run_dkg_sign_v2() {
        for _ in 0..4 {
            run_dkg_sign::<FireCoordinator<v2::Aggregator>, v2::Signer>(5, 2);
        }
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn check_signature_shares_v1() {
        check_signature_shares::<FireCoordinator<v1::Aggregator>, v1::Signer>(
            5,
            2,
            SignatureType::Frost,
            vec![1, 2],
        );
        check_signature_shares::<FireCoordinator<v1::Aggregator>, v1::Signer>(
            5,
            2,
            SignatureType::Schnorr,
            vec![1, 2],
        );
        check_signature_shares::<FireCoordinator<v1::Aggregator>, v1::Signer>(
            5,
            2,
            SignatureType::Taproot(None),
            vec![1, 2],
        );
        check_signature_shares::<FireCoordinator<v1::Aggregator>, v1::Signer>(
            5,
            2,
            SignatureType::Taproot(Some([23u8; 32])),
            vec![1, 2],
        );
    }

    #[test]
    fn check_signature_shares_v2() {
        check_signature_shares::<FireCoordinator<v2::Aggregator>, v2::Signer>(
            5,
            2,
            SignatureType::Frost,
            vec![0],
        );
        check_signature_shares::<FireCoordinator<v2::Aggregator>, v2::Signer>(
            5,
            2,
            SignatureType::Schnorr,
            vec![0],
        );
        check_signature_shares::<FireCoordinator<v2::Aggregator>, v2::Signer>(
            5,
            2,
            SignatureType::Taproot(None),
            vec![0],
        );
        check_signature_shares::<FireCoordinator<v2::Aggregator>, v2::Signer>(
            5,
            2,
            SignatureType::Taproot(Some([23u8; 32])),
            vec![0],
        );
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn all_signers_dkg_v1() {
        all_signers_dkg::<v1::Aggregator, v1::Signer>(5, 2);
    }

    #[test]
    fn all_signers_dkg_v2() {
        all_signers_dkg::<v2::Aggregator, v2::Signer>(5, 2);
    }

    fn all_signers_dkg<Aggregator: AggregatorTrait, SignerType: SignerTrait>(
        num_signers: u32,
        keys_per_signer: u32,
    ) -> (Vec<FireCoordinator<Aggregator>>, Vec<Signer<SignerType>>) {
        let (mut coordinators, mut signers) =
            setup::<FireCoordinator<Aggregator>, SignerType>(num_signers, keys_per_signer);

        // We have started a dkg round
        let message = coordinators
            .first_mut()
            .unwrap()
            .start_dkg_round(None)
            .unwrap();
        assert!(coordinators
            .first()
            .unwrap()
            .get_aggregate_public_key()
            .is_none());
        assert_eq!(coordinators.first().unwrap().state, State::DkgPublicGather);

        // Send the DKG Begin message to all signers and gather responses by sharing with all other signers and coordinators
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &[message]);
        assert!(operation_results.is_empty());
        for coordinator in &coordinators {
            assert_eq!(coordinator.state, State::DkgPublicSharesDoneGather);
        }

        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(&outbound_messages[0].msg, Message::DkgPublicSharesDone(_)),
            "Expected DkgPublicSharesDone message"
        );

        // Send DkgPublicSharesDone to signers and collect their acks back to the coordinator
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
        assert!(operation_results.is_empty());
        for coordinator in &coordinators {
            assert_eq!(coordinator.state, State::DkgPrivateGather);
        }

        // Successfully got an Aggregate Public Key...
        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(&outbound_messages[0].msg, Message::DkgPrivateBegin(_)),
            "Expected DkgPrivateBegin message"
        );
        // Send the DKG Private Begin message to all signers and share their responses with the coordinators and signers
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
        assert!(operation_results.is_empty());
        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(outbound_messages[0].msg, Message::DkgPrivateSharesDone(_)),
            "Expected DkgPrivateSharesDone message"
        );

        // Send DkgPrivateSharesDone to signers and collect their acks back to the coordinator
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
        assert!(operation_results.is_empty());
        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(outbound_messages[0].msg, Message::DkgEndBegin(_)),
            "Expected DkgEndBegin message"
        );

        // Send the DkgEndBegin message to all signers and share their responses with the coordinators and signers
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
        assert!(outbound_messages.is_empty());
        assert_eq!(operation_results.len(), 1);
        let OperationResult::Dkg(point) = operation_results[0] else {
            panic!("Expected Dkg Operation result");
        };
        assert_ne!(point, Point::default());
        for coordinator in coordinators.iter() {
            assert_eq!(coordinator.get_aggregate_public_key(), Some(point));
            assert_eq!(coordinator.get_state(), State::Idle);
        }
        (coordinators, signers)
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn missing_public_keys_dkg_v1() {
        missing_public_keys_dkg::<v1::Aggregator, v1::Signer>(10, 1);
    }

    #[test]
    fn missing_public_keys_dkg_v2() {
        missing_public_keys_dkg::<v2::Aggregator, v2::Signer>(10, 1);
    }

    fn missing_public_keys_dkg<Aggregator: AggregatorTrait, SignerType: SignerTrait>(
        num_signers: u32,
        keys_per_signer: u32,
    ) -> (Vec<FireCoordinator<Aggregator>>, Vec<Signer<SignerType>>) {
        let (mut coordinators, signers) =
            setup::<FireCoordinator<Aggregator>, SignerType>(num_signers, keys_per_signer);

        // Start a DKG round where we will not allow all signers to recv DkgBegin, so they will not respond with DkgPublicShares
        let message = coordinators
            .first_mut()
            .unwrap()
            .start_dkg_round(None)
            .unwrap();
        assert!(coordinators
            .first()
            .unwrap()
            .get_aggregate_public_key()
            .is_none());
        assert_eq!(coordinators.first().unwrap().state, State::DkgPublicGather);

        let mut minimum_coordinators = coordinators.clone();
        let mut minimum_signers = signers.clone();

        // Let us also remove that signers public key from the config including all of its key ids
        let mut removed_signer = minimum_signers.pop().expect("Failed to pop signer");
        let public_key = removed_signer
            .public_keys
            .signers
            .remove(&removed_signer.signer_id)
            .expect("Failed to remove public key");
        removed_signer
            .public_keys
            .key_ids
            .retain(|_k, pk| pk.to_bytes() != public_key.to_bytes());

        for signer in minimum_signers.iter_mut() {
            // Overwrite all other signers to use the new public keys missing the removed signers public key
            signer.public_keys = removed_signer.public_keys.clone();
        }

        // Send the DKG Begin message to minimum signers and gather responses by sharing with signers and coordinator
        let (outbound_messages, operation_results) = feedback_messages(
            &mut minimum_coordinators,
            &mut minimum_signers,
            from_ref(&message),
        );

        assert!(outbound_messages.is_empty());
        assert!(operation_results.is_empty());
        assert_eq!(coordinators.first().unwrap().state, State::DkgPublicGather,);

        let (outbound_messages, operation_results) = force_timeout(&mut minimum_coordinators);

        assert!(outbound_messages.is_some());
        assert!(operation_results.is_none());
        assert_eq!(
            minimum_coordinators.first().unwrap().state,
            State::DkgPublicSharesDoneGather,
        );

        // Feed DkgPublicSharesDone to signers, get acks back to coordinator
        let (outbound_messages, operation_results) = feedback_messages(
            &mut minimum_coordinators,
            &mut minimum_signers,
            &[outbound_messages.unwrap()],
        );
        assert!(operation_results.is_empty());
        assert_eq!(
            minimum_coordinators.first().unwrap().state,
            State::DkgPrivateGather,
        );
        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(&outbound_messages[0].msg, Message::DkgPrivateBegin(_)),
            "Expected DkgPrivateBegin message"
        );
        (minimum_coordinators, minimum_signers)
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn minimum_signers_dkg_v1() {
        minimum_signers_dkg::<v1::Aggregator, v1::Signer>(10, 2);
    }

    #[test]
    fn minimum_signers_dkg_v2() {
        minimum_signers_dkg::<v2::Aggregator, v2::Signer>(10, 2);
    }

    fn minimum_signers_dkg<Aggregator: AggregatorTrait, SignerType: SignerTrait>(
        num_signers: u32,
        keys_per_signer: u32,
    ) -> (Vec<FireCoordinator<Aggregator>>, Vec<Signer<SignerType>>) {
        let (coordinators, signers) =
            setup::<FireCoordinator<Aggregator>, SignerType>(num_signers, keys_per_signer);

        // Start a DKG round where we will not allow all signers to recv DkgBegin, so they will not respond with DkgPublicShares

        // DKG threshold is 9/10, so need to remove 1
        let num_signers_to_remove = 1;

        let mut minimum_coordinators = coordinators.clone();
        let mut minimum_signers = signers.clone();

        minimum_signers.truncate(minimum_signers.len().saturating_sub(num_signers_to_remove));

        let message = minimum_coordinators
            .first_mut()
            .unwrap()
            .start_dkg_round(None)
            .unwrap();
        assert!(minimum_coordinators
            .first()
            .unwrap()
            .get_aggregate_public_key()
            .is_none());
        assert_eq!(
            minimum_coordinators.first().unwrap().state,
            State::DkgPublicGather
        );

        // Send the DKG Begin message to minimum signers and gather responses by sharing with signers and coordinator
        let (outbound_messages, operation_results) = feedback_messages(
            &mut minimum_coordinators,
            &mut minimum_signers,
            from_ref(&message),
        );

        assert!(outbound_messages.is_empty());
        assert!(operation_results.is_empty());
        assert_eq!(
            minimum_coordinators.first().unwrap().state,
            State::DkgPublicGather,
        );

        let (outbound_messages, operation_results) = force_timeout(&mut minimum_coordinators);

        assert!(outbound_messages.is_some());
        assert!(operation_results.is_none());
        assert_eq!(
            minimum_coordinators.first().unwrap().state,
            State::DkgPublicSharesDoneGather,
        );

        // Feed DkgPublicSharesDone to signers, get acks back to coordinator
        let (_outbound_messages, operation_results) = feedback_messages(
            &mut minimum_coordinators,
            &mut minimum_signers,
            &[outbound_messages.unwrap()],
        );
        assert!(operation_results.is_empty());
        assert_eq!(
            minimum_coordinators.first().unwrap().state,
            State::DkgPrivateGather,
        );

        // Run DKG again with fresh coordinator and signers, this time allow gathering DkgPublicShares but timeout getting DkgEnd
        let mut minimum_coordinators = coordinators.clone();
        let mut minimum_signers = signers.clone();

        // Send the DKG Begin message to all signers and gather responses by sharing with all other signers and coordinator
        let (outbound_messages, operation_results) =
            feedback_messages(&mut minimum_coordinators, &mut minimum_signers, &[message]);
        assert!(operation_results.is_empty());
        assert_eq!(
            minimum_coordinators.first().unwrap().state,
            State::DkgPublicSharesDoneGather
        );

        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(&outbound_messages[0].msg, Message::DkgPublicSharesDone(_)),
            "Expected DkgPublicSharesDone message"
        );

        // Send DkgPublicSharesDone to signers and collect their acks back to the coordinator
        let (outbound_messages, operation_results) = feedback_messages(
            &mut minimum_coordinators,
            &mut minimum_signers,
            &outbound_messages,
        );
        assert!(operation_results.is_empty());
        assert_eq!(
            minimum_coordinators.first().unwrap().state,
            State::DkgPrivateGather
        );

        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(outbound_messages[0].msg, Message::DkgPrivateBegin(_)),
            "Expected DkgPrivateBegin message"
        );

        // now remove signers so the set is minimum
        minimum_signers.truncate(minimum_signers.len().saturating_sub(num_signers_to_remove));

        // Send the DKG Private Begin message to minimum signers and share their responses with the coordinator and signers
        let (outbound_messages, operation_results) = feedback_messages(
            &mut minimum_coordinators,
            &mut minimum_signers,
            &outbound_messages,
        );
        assert!(outbound_messages.is_empty());
        assert!(operation_results.is_empty());
        assert_eq!(
            minimum_coordinators.first().unwrap().state,
            State::DkgPrivateGather,
        );

        let (outbound_message, operation_result) = force_timeout(&mut minimum_coordinators);

        assert!(outbound_message.is_some());
        assert!(operation_result.is_none());
        assert!(
            matches!(
                outbound_message.clone().unwrap().msg,
                Message::DkgPrivateSharesDone(_)
            ),
            "Expected DkgPrivateSharesDone message"
        );
        assert_eq!(
            minimum_coordinators.first().unwrap().state,
            State::DkgPrivateSharesDoneGather,
        );

        // Send DkgPrivateSharesDone to signers and collect their acks back to the coordinator
        let (outbound_messages, operation_results) = feedback_messages(
            &mut minimum_coordinators,
            &mut minimum_signers,
            &[outbound_message.unwrap()],
        );
        assert!(operation_results.is_empty());
        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(outbound_messages[0].msg, Message::DkgEndBegin(_)),
            "Expected DkgEndBegin message"
        );
        assert_eq!(
            minimum_coordinators.first().unwrap().state,
            State::DkgEndGather,
        );

        // Send the DkgEndBegin message to all signers and share their responses with the coordinator and signers
        let (outbound_messages, operation_results) = feedback_messages(
            &mut minimum_coordinators,
            &mut minimum_signers,
            &outbound_messages,
        );
        assert!(outbound_messages.is_empty());
        assert_eq!(operation_results.len(), 1);
        let OperationResult::Dkg(point) = operation_results[0] else {
            panic!("Expected Dkg Operation result");
        };
        assert_ne!(point, Point::default());
        for coordinator in minimum_coordinators.iter() {
            assert_eq!(coordinator.get_aggregate_public_key(), Some(point));
            assert_eq!(coordinator.get_state(), State::Idle);
        }

        (minimum_coordinators, minimum_signers)
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn insufficient_signers_dkg_v1() {
        insufficient_signers_dkg::<v1::Aggregator, v1::Signer>();
    }

    #[test]
    fn insufficient_signers_dkg_v2() {
        insufficient_signers_dkg::<v2::Aggregator, v2::Signer>();
    }

    fn insufficient_signers_dkg<Aggregator: AggregatorTrait, Signer: SignerTrait>() {
        let num_signers = 10;
        let keys_per_signer = 2;
        let (coordinators, signers) =
            setup::<FireCoordinator<Aggregator>, Signer>(num_signers, keys_per_signer);

        // Start a DKG round where we will not allow all signers to recv DkgBegin, so they will not respond with DkgPublicShares

        // DKG threshold is 9/10, so need to remove 2
        let num_signers_to_remove = 2;

        let mut insufficient_coordinators = coordinators.clone();
        let mut insufficient_signers = signers.clone();

        insufficient_signers.truncate(
            insufficient_signers
                .len()
                .saturating_sub(num_signers_to_remove),
        );

        let message = insufficient_coordinators
            .first_mut()
            .unwrap()
            .start_dkg_round(None)
            .unwrap();
        assert!(insufficient_coordinators
            .first()
            .unwrap()
            .get_aggregate_public_key()
            .is_none());
        assert_eq!(
            insufficient_coordinators.first().unwrap().state,
            State::DkgPublicGather
        );

        // Send the DKG Begin message to insufficient signers and gather responses by sharing with signers and coordinator
        let (outbound_messages, operation_results) = feedback_messages(
            &mut insufficient_coordinators,
            &mut insufficient_signers,
            from_ref(&message),
        );

        // Failed to get an aggregate public key
        assert!(outbound_messages.is_empty());
        assert!(operation_results.is_empty());
        for coordinator in &insufficient_coordinators {
            assert_eq!(coordinator.state, State::DkgPublicGather);
        }

        let (outbound_message, operation_result) = force_timeout(&mut insufficient_coordinators);

        assert!(outbound_message.is_none());
        assert!(operation_result.is_some());
        assert_eq!(
            insufficient_coordinators.first().unwrap().state,
            State::DkgPublicGather,
        );
        assert!(
            matches!(
                operation_result.unwrap(),
                OperationResult::DkgError(DkgError::DkgPublicTimeout(_))
            ),
            "Expected OperationResult::DkgError(DkgError::DkgPublicTimeout"
        );

        // Run DKG again with fresh coordinator and signers, this time allow gathering DkgPublicShares but timeout getting DkgEnd
        let mut insufficient_coordinator = coordinators.clone();
        let mut insufficient_signers = signers.clone();

        // Send the DKG Begin message to all signers and gather responses by sharing with all other signers and coordinator
        let (outbound_messages, operation_results) = feedback_messages(
            &mut insufficient_coordinator,
            &mut insufficient_signers,
            &[message],
        );
        assert!(operation_results.is_empty());
        assert_eq!(
            insufficient_coordinator.first().unwrap().state,
            State::DkgPublicSharesDoneGather
        );

        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(&outbound_messages[0].msg, Message::DkgPublicSharesDone(_)),
            "Expected DkgPublicSharesDone message"
        );

        // Send DkgPublicSharesDone to signers and collect their acks back to the coordinator
        let (outbound_messages, operation_results) = feedback_messages(
            &mut insufficient_coordinator,
            &mut insufficient_signers,
            &outbound_messages,
        );
        assert!(operation_results.is_empty());
        assert_eq!(
            insufficient_coordinator.first().unwrap().state,
            State::DkgPrivateGather
        );

        // Successfully got an Aggregate Public Key...
        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(outbound_messages[0].msg, Message::DkgPrivateBegin(_)),
            "Expected DkgPrivateBegin message"
        );

        // now remove signers so the set is insufficient
        insufficient_signers.truncate(
            insufficient_signers
                .len()
                .saturating_sub(num_signers_to_remove),
        );

        // Send the DKG Private Begin message to insufficient signers and share their responses with the coordinator and signers
        let (outbound_messages, operation_results) = feedback_messages(
            &mut insufficient_coordinator,
            &mut insufficient_signers,
            &outbound_messages,
        );
        assert!(outbound_messages.is_empty());
        assert!(operation_results.is_empty());
        assert_eq!(
            insufficient_coordinator.first().unwrap().state,
            State::DkgPrivateGather,
        );

        let (outbound_message, operation_result) = force_timeout(&mut insufficient_coordinator);

        assert!(outbound_message.is_none());
        assert!(operation_result.is_some());
        assert_eq!(
            insufficient_coordinator.first().unwrap().state,
            State::DkgPrivateGather,
        );
        assert!(
            matches!(
                operation_result.unwrap(),
                OperationResult::DkgError(DkgError::DkgPrivateTimeout(_))
            ),
            "Expected OperationResult::DkgError(DkgError::DkgPrivateTimeout)"
        );
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn malicious_signers_dkg_v1() {
        malicious_signers_dkg::<v1::Aggregator, v1::Signer>(5, 2);
    }

    #[test]
    fn malicious_signers_dkg_v2() {
        malicious_signers_dkg::<v2::Aggregator, v2::Signer>(5, 2);
    }

    fn malicious_signers_dkg<Aggregator: AggregatorTrait, SignerType: SignerTrait>(
        num_signers: u32,
        keys_per_signer: u32,
    ) -> (Vec<FireCoordinator<Aggregator>>, Vec<Signer<SignerType>>) {
        let (mut coordinators, mut signers) =
            setup::<FireCoordinator<Aggregator>, SignerType>(num_signers, keys_per_signer);

        // We have started a dkg round
        let message = coordinators
            .first_mut()
            .unwrap()
            .start_dkg_round(None)
            .unwrap();
        assert!(coordinators
            .first()
            .unwrap()
            .get_aggregate_public_key()
            .is_none());
        assert_eq!(coordinators.first().unwrap().state, State::DkgPublicGather);

        // Send the DKG Begin message to all signers and gather responses by sharing with all other signers and coordinators
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &[message]);
        assert!(operation_results.is_empty());
        for coordinator in &coordinators {
            assert_eq!(coordinator.state, State::DkgPublicSharesDoneGather);
        }

        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(&outbound_messages[0].msg, Message::DkgPublicSharesDone(_)),
            "Expected DkgPublicSharesDone message"
        );

        // Send DkgPublicSharesDone to signers and collect their acks back to the coordinator
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
        assert!(operation_results.is_empty());
        for coordinator in &coordinators {
            assert_eq!(coordinator.state, State::DkgPrivateGather);
        }

        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(outbound_messages[0].msg, Message::DkgPrivateBegin(_)),
            "Expected DkgPrivateBegin message"
        );

        // Send the DKG Private Begin message to all signers and share their responses with the coordinators and signers, but mutate one signer's DkgPrivateShares so it is marked malicious
        let (outbound_messages, operation_results) = feedback_mutated_messages(
            &mut coordinators,
            &mut signers,
            &outbound_messages,
            |signer, msgs| {
                if signer.signer_id != 0 {
                    return msgs;
                }
                msgs.iter()
                    .map(|packet| {
                        let Message::DkgPrivateShares(shares) = &packet.msg else {
                            return packet.clone();
                        };
                        // mutate one of the shares
                        let sshares: Vec<(u32, HashMap<u32, Vec<u8>>)> = shares
                            .shares
                            .iter()
                            .map(|(src_party_id, share_map)| {
                                (
                                    *src_party_id,
                                    share_map
                                        .iter()
                                        .map(|(dst_key_id, bytes)| {
                                            let mut bytes = bytes.clone();
                                            bytes.insert(0, 234);
                                            (*dst_key_id, bytes)
                                        })
                                        .collect(),
                                )
                            })
                            .collect();

                        Packet {
                            version: WIRE_VERSION,
                            msg: Message::DkgPrivateShares(DkgPrivateShares {
                                dkg_id: shares.dkg_id,
                                signer_id: shares.signer_id,
                                shares: sshares.clone(),
                            }),
                            sig: vec![],
                        }
                    })
                    .collect()
            },
        );
        assert!(operation_results.is_empty());
        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(outbound_messages[0].msg, Message::DkgPrivateSharesDone(_)),
            "Expected DkgPrivateSharesDone message"
        );

        // Send DkgPrivateSharesDone to signers and collect their acks back to the coordinator
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
        assert!(operation_results.is_empty());
        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(outbound_messages[0].msg, Message::DkgEndBegin(_)),
            "Expected DkgEndBegin message"
        );

        // Send the DkgEndBegin message to all signers and share their responses with the coordinators and signers
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
        assert!(outbound_messages.is_empty());
        assert_eq!(operation_results.len(), 1);
        let OperationResult::DkgError(DkgError::DkgEndFailure {
            reported_failures, ..
        }) = &operation_results[0]
        else {
            panic!("Expected OperationResult::DkgError(DkgError::DkgEndFailure");
        };

        for (_signer_id, dkg_failure) in reported_failures {
            let DkgFailure::BadPrivateShares(bad_share_map) = dkg_failure else {
                panic!("Expected DkgFailure::BadPrivateShares");
            };
            for (bad_signer_id, _bad_private_share) in bad_share_map {
                assert_eq!(*bad_signer_id, 0u32);
            }
        }
        (coordinators, signers)
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn bad_poly_length_dkg_v1() {
        bad_poly_length_dkg::<v1::Aggregator, v1::Signer>(5, 2);
    }

    #[test]
    fn bad_poly_length_dkg_v2() {
        bad_poly_length_dkg::<v2::Aggregator, v2::Signer>(5, 2);
    }

    fn bad_poly_length_dkg<Aggregator: AggregatorTrait, SignerType: SignerTrait>(
        num_signers: u32,
        keys_per_signer: u32,
    ) -> (Vec<FireCoordinator<Aggregator>>, Vec<Signer<SignerType>>) {
        let (mut coordinators, mut signers) =
            setup::<FireCoordinator<Aggregator>, SignerType>(num_signers, keys_per_signer);

        // We have started a dkg round
        let message = coordinators
            .first_mut()
            .unwrap()
            .start_dkg_round(None)
            .unwrap();
        assert!(coordinators
            .first()
            .unwrap()
            .get_aggregate_public_key()
            .is_none());
        assert_eq!(coordinators.first().unwrap().state, State::DkgPublicGather);

        // Send the DkgBegin message to all signers and share their responses with the coordinators and signers, but mutate two signers' DkgPublicShares: make one polynomial larger than the threshold, and the other smaller
        let (outbound_messages, operation_results) = feedback_mutated_messages(
            &mut coordinators,
            &mut signers,
            &[message],
            |signer, msgs| {
                if signer.signer_id != 0 && signer.signer_id != 1 {
                    return msgs;
                }
                msgs.iter()
                    .map(|packet| {
                        let Message::DkgPublicShares(shares) = &packet.msg else {
                            return packet.clone();
                        };
                        let comms = shares
                            .comms
                            .iter()
                            .map(|(id, comm)| {
                                let mut c = comm.clone();
                                if signer.signer_id == 0 {
                                    c.poly.push(Point::new());
                                } else {
                                    c.poly.pop();
                                }
                                (*id, c)
                            })
                            .collect();
                        Packet {
                            version: WIRE_VERSION,
                            msg: Message::DkgPublicShares(DkgPublicShares {
                                dkg_id: shares.dkg_id,
                                signer_id: shares.signer_id,
                                comms,
                                kex_public_key: Point::new(),
                                kex_proof: schnorr::Proof {
                                    R: Point::new(),
                                    s: Scalar::new(),
                                },
                            }),
                            sig: vec![],
                        }
                    })
                    .collect()
            },
        );

        assert!(operation_results.is_empty());
        for coordinator in &coordinators {
            assert_eq!(coordinator.state, State::DkgPublicSharesDoneGather);
        }

        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(&outbound_messages[0].msg, Message::DkgPublicSharesDone(_)),
            "Expected DkgPublicSharesDone message"
        );

        // Send DkgPublicSharesDone to signers and collect their acks back to the coordinator
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
        assert!(operation_results.is_empty());
        for coordinator in &coordinators {
            assert_eq!(coordinator.state, State::DkgPrivateGather);
        }

        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(outbound_messages[0].msg, Message::DkgPrivateBegin(_)),
            "Expected DkgPrivateBegin message"
        );

        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
        assert!(operation_results.is_empty());
        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(outbound_messages[0].msg, Message::DkgPrivateSharesDone(_)),
            "Expected DkgPrivateSharesDone message"
        );

        // Send DkgPrivateSharesDone to signers and collect their acks back to the coordinator
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
        assert!(operation_results.is_empty());
        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(outbound_messages[0].msg, Message::DkgEndBegin(_)),
            "Expected DkgEndBegin message"
        );

        // Send the DkgEndBegin message to all signers and share their responses with the coordinators and signers
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
        assert!(outbound_messages.is_empty());
        assert_eq!(operation_results.len(), 1);
        let OperationResult::DkgError(DkgError::DkgEndFailure {
            reported_failures, ..
        }) = &operation_results[0]
        else {
            panic!("Expected OperationResult::DkgError(DkgError::DkgEndFailure)");
        };

        for (_signer_id, dkg_failure) in reported_failures {
            let DkgFailure::BadPublicShares(bad_shares) = dkg_failure else {
                panic!("Expected DkgFailure::BadPublicShares");
            };
            for bad_signer_id in bad_shares {
                assert!(*bad_signer_id == 0u32 || *bad_signer_id == 1u32);
            }
        }
        (coordinators, signers)
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn all_signers_sign_v1() {
        all_signers_sign::<v1::Aggregator, v1::Signer>();
    }

    #[test]
    fn all_signers_sign_v2() {
        all_signers_sign::<v2::Aggregator, v2::Signer>();
    }

    fn all_signers_sign<Aggregator: AggregatorTrait, Signer: SignerTrait>() {
        let (mut coordinators, mut signers) = all_signers_dkg::<Aggregator, Signer>(5, 2);

        // We have started a signing round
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

        // Send the message to all signers and gather responses by sharing with all other signers and coordinator
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &[message]);
        assert!(operation_results.is_empty());
        for coordinator in &coordinators {
            assert_eq!(coordinator.state, State::SigShareGather(signature_type));
        }

        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(outbound_messages[0].msg, Message::SignatureShareRequest(_)),
            "Expected SignatureShareRequest message"
        );
        // Send the SignatureShareRequest message to all signers and share their responses with the coordinator and signers
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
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
    fn sign_threshold_sign_v1() {
        sign_threshold_sign::<v1::Aggregator, v1::Signer>();
    }

    #[test]
    fn sign_threshold_sign_v2() {
        sign_threshold_sign::<v2::Aggregator, v2::Signer>();
    }

    fn sign_threshold_sign<Aggregator: AggregatorTrait, Signer: SignerTrait>() {
        let (mut coordinators, mut signers) = all_signers_dkg::<Aggregator, Signer>(5, 2);

        // change the sign_threshold to num_keys
        for coordinator in &mut coordinators {
            coordinator.config.sign_threshold = coordinator.config.num_keys;
        }

        // We have started a signing round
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

        // Send the message to all signers and gather responses by sharing with all other signers and coordinator
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &[message]);
        assert!(operation_results.is_empty());
        for coordinator in &coordinators {
            assert_eq!(coordinator.state, State::SigShareGather(signature_type));
        }

        // check to see that we have nonces from all signers
        for coordinator in &coordinators {
            let sign_round_info = &coordinator.message_nonces[&msg];
            assert_eq!(sign_round_info.public_nonces.len(), signers.len());
        }

        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(outbound_messages[0].msg, Message::SignatureShareRequest(_)),
            "Expected SignatureShareRequest message"
        );
        // Send the SignatureShareRequest message to all signers and share their responses with the coordinator and signers
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);

        // check to see that we have signature shares from all signers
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
    fn minimum_signers_sign_v1() {
        minimum_signers_sign::<v1::Aggregator, v1::Signer>();
    }

    #[test]
    fn minimum_signers_sign_v2() {
        minimum_signers_sign::<v2::Aggregator, v2::Signer>();
    }

    fn minimum_signers_sign<Aggregator: AggregatorTrait, Signer: SignerTrait>() {
        let num_signers = 10;
        let keys_per_signer = 2;

        let (mut coordinators, mut signers) =
            minimum_signers_dkg::<Aggregator, Signer>(num_signers, keys_per_signer);
        let config = coordinators.first().unwrap().get_config();

        // Figure out how many signers we can remove and still be above the threshold
        let num_keys = config.num_keys as f64;
        let threshold = config.threshold as f64;
        let mut num_signers_to_remove =
            ((num_keys - threshold) / keys_per_signer as f64).floor() as usize;
        if num_signers as usize > signers.len() {
            num_signers_to_remove -= (num_signers - signers.len() as u32) as usize;
        }

        signers.truncate(signers.len().saturating_sub(num_signers_to_remove));

        // Start a signing round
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

        // Send the message to all signers and gather responses by sharing with all other signers and coordinator
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &[message]);
        assert!(operation_results.is_empty());
        for coordinator in &coordinators {
            assert_eq!(coordinator.state, State::SigShareGather(signature_type));
        }

        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(outbound_messages[0].msg, Message::SignatureShareRequest(_)),
            "Expected SignatureShareRequest message"
        );
        // Send the SignatureShareRequest message to all signers and share their responses with the coordinator and signers
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
        assert!(outbound_messages.is_empty());
        assert_eq!(operation_results.len(), 1);
        let OperationResult::Sign(sig) = &operation_results[0] else {
            panic!("Expected Signature Operation result");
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
    fn missing_public_keys_sign_v1() {
        missing_public_keys_sign::<v1::Aggregator, v1::Signer>();
    }

    #[test]
    fn missing_public_keys_sign_v2() {
        missing_public_keys_sign::<v2::Aggregator, v2::Signer>();
    }

    fn missing_public_keys_sign<Aggregator: AggregatorTrait, Signer: SignerTrait>() {
        let num_signers = 10;
        let keys_per_signer = 2;

        let (mut coordinators, mut signers) =
            all_signers_dkg::<Aggregator, Signer>(num_signers, keys_per_signer);

        // Let us also remove that signers public key from the config including all of its key ids
        let mut removed_signer = signers.pop().expect("Failed to pop signer");
        let public_key = removed_signer
            .public_keys
            .signers
            .remove(&removed_signer.signer_id)
            .expect("Failed to remove public key");
        removed_signer
            .public_keys
            .key_ids
            .retain(|_k, pk| pk.to_bytes() != public_key.to_bytes());

        for signer in signers.iter_mut() {
            signer.public_keys = removed_signer.public_keys.clone();
        }

        // Start a signing round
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

        // Send the message to all signers and gather responses by sharing with all other signers and coordinator
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &[message]);
        assert!(operation_results.is_empty());
        for coordinator in &coordinators {
            assert_eq!(coordinator.state, State::SigShareGather(signature_type));
        }

        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(&outbound_messages[0].msg, Message::SignatureShareRequest(_)),
            "Expected SignatureShareRequest message"
        );
        // Send the SignatureShareRequest message to all signers and share their responses with the coordinator and signers
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
        assert!(outbound_messages.is_empty());
        assert_eq!(operation_results.len(), 1);
        let OperationResult::Sign(sig) = &operation_results[0] else {
            panic!("Expected Signature Operation result");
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
    fn insufficient_signers_sign_v1() {
        insufficient_signers_sign::<v1::Aggregator, v1::Signer>();
    }

    #[test]
    fn insufficient_signers_sign_v2() {
        insufficient_signers_sign::<v2::Aggregator, v2::Signer>();
    }

    fn insufficient_signers_sign<Aggregator: AggregatorTrait, Signer: SignerTrait>() {
        let num_signers = 5;
        let keys_per_signer = 2;
        let (mut coordinators, mut signers) =
            setup::<FireCoordinator<Aggregator>, Signer>(num_signers, keys_per_signer);
        let config = coordinators.first().unwrap().get_config();

        // We have started a dkg round
        let message = coordinators
            .first_mut()
            .unwrap()
            .start_dkg_round(None)
            .unwrap();
        assert!(coordinators
            .first()
            .unwrap()
            .get_aggregate_public_key()
            .is_none());
        assert_eq!(coordinators.first().unwrap().state, State::DkgPublicGather);

        // Send the DKG Begin message to all signers and gather responses by sharing with all other signers and coordinator
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &[message]);
        assert!(operation_results.is_empty());
        for coordinator in &coordinators {
            assert_eq!(coordinator.state, State::DkgPublicSharesDoneGather);
        }

        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(&outbound_messages[0].msg, Message::DkgPublicSharesDone(_)),
            "Expected DkgPublicSharesDone message"
        );

        // Send DkgPublicSharesDone to signers and collect their acks back to the coordinator
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
        assert!(operation_results.is_empty());
        for coordinator in &coordinators {
            assert_eq!(coordinator.state, State::DkgPrivateGather);
        }

        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(&outbound_messages[0].msg, Message::DkgPrivateBegin(_)),
            "Expected DkgPrivateBegin message"
        );

        // Send the DKG Private Begin message to all signers and share their responses with the coordinators and signers
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
        assert!(operation_results.is_empty());
        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(&outbound_messages[0].msg, Message::DkgPrivateSharesDone(_)),
            "Expected DkgPrivateSharesDone message"
        );

        // Send DkgPrivateSharesDone to signers and collect their acks back to the coordinator
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
        assert!(operation_results.is_empty());
        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(&outbound_messages[0].msg, Message::DkgEndBegin(_)),
            "Expected DkgEndBegin message"
        );

        // Send the DKG End Begin message to all signers and share their responses with the coordinator and signers
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
        assert!(outbound_messages.is_empty());
        assert_eq!(operation_results.len(), 1);
        let OperationResult::Dkg(point) = operation_results[0] else {
            panic!("Expected Dkg Operationr result");
        };
        assert_ne!(point, Point::default());
        for coordinator in &coordinators {
            assert_eq!(coordinator.get_aggregate_public_key(), Some(point));
            assert_eq!(coordinator.state, State::Idle);
        }

        // Figure out how many signers we can remove and still be above the threshold
        let num_keys = config.num_keys as f64;
        let threshold = config.threshold as f64;
        let num_signers_to_remove =
            (((num_keys - threshold) / keys_per_signer as f64).floor() + 1_f64) as usize;
        let mut insufficient_coordinators = coordinators.clone();
        let mut insufficient_signers = signers.clone();

        insufficient_signers.truncate(
            insufficient_signers
                .len()
                .saturating_sub(num_signers_to_remove),
        );

        // Start a signing round with an insufficient number of signers
        let msg = "It was many and many a year ago, in a kingdom by the sea"
            .as_bytes()
            .to_vec();
        let signature_type = SignatureType::Frost;
        let message = insufficient_coordinators
            .first_mut()
            .unwrap()
            .start_signing_round(&msg, signature_type, None)
            .unwrap();
        assert_eq!(
            insufficient_coordinators.first().unwrap().state,
            State::NonceGather(signature_type)
        );

        // Send the message to all signers and gather responses by sharing with all other signers and coordinator
        let (outbound_messages, operation_results) = feedback_messages(
            &mut insufficient_coordinators,
            &mut insufficient_signers,
            &[message],
        );
        assert!(operation_results.is_empty());
        for coordinator in &insufficient_coordinators {
            assert_eq!(coordinator.state, State::NonceGather(signature_type));
        }

        assert!(outbound_messages.is_empty());

        let (outbound_message, operation_result) = force_timeout(&mut insufficient_coordinators);

        assert!(outbound_message.is_none());
        assert!(operation_result.is_some());
        for coordinator in &insufficient_coordinators {
            assert_eq!(coordinator.state, State::NonceGather(signature_type));
        }

        assert!(
            matches!(
                operation_result.unwrap(),
                OperationResult::SignError(SignError::NonceTimeout(..))
            ),
            "Expected OperationResult::SignError(SignError::NonceTimeout)"
        );

        // Start a new signing round with a sufficient number of signers for nonces but not sig shares
        let mut insufficient_coordinators = coordinators.clone();
        let mut insufficient_signers = signers.clone();

        let message = insufficient_coordinators
            .first_mut()
            .unwrap()
            .start_signing_round(&msg, signature_type, None)
            .unwrap();
        assert_eq!(
            insufficient_coordinators.first().unwrap().state,
            State::NonceGather(signature_type)
        );

        // Send the message to all signers and gather responses by sharing with all other signers and insufficient_coordinator
        let (outbound_messages, operation_results) = feedback_messages(
            &mut insufficient_coordinators,
            &mut insufficient_signers,
            &[message],
        );
        assert!(operation_results.is_empty());
        for coordinator in &insufficient_coordinators {
            assert_eq!(coordinator.state, State::SigShareGather(signature_type));
        }

        assert_eq!(outbound_messages.len(), 1);

        let mut malicious = Vec::new();

        // now remove signers so the number is insufficient
        let num_signers_to_drain = insufficient_signers
            .len()
            .saturating_sub(num_signers_to_remove);
        malicious.extend(insufficient_signers.drain(num_signers_to_drain..));

        // Send the SignatureShareRequest message to all signers and share their responses with the coordinator and signers
        let (outbound_messages, operation_results) = feedback_messages(
            &mut insufficient_coordinators,
            &mut insufficient_signers,
            &outbound_messages,
        );
        assert!(outbound_messages.is_empty());
        assert!(operation_results.is_empty());

        for coordinator in &insufficient_coordinators {
            assert_eq!(coordinator.state, State::SigShareGather(signature_type));
        }

        let (outbound_message, operation_result) = force_timeout(&mut insufficient_coordinators);

        assert!(outbound_message.is_some());
        assert!(operation_result.is_none());
        assert_eq!(
            insufficient_coordinators.first().unwrap().state,
            State::NonceGather(signature_type)
        );

        // put the malicious signers back in
        insufficient_signers.append(&mut malicious);

        // Send the NonceRequest message to all signers and share their responses with the coordinator and signers
        let (outbound_messages, operation_results) = feedback_messages(
            &mut insufficient_coordinators,
            &mut insufficient_signers,
            &[outbound_message.unwrap()],
        );
        assert_eq!(outbound_messages.len(), 1);
        assert!(operation_results.is_empty());

        for coordinator in &insufficient_coordinators {
            assert_eq!(coordinator.state, State::SigShareGather(signature_type));
        }

        // again remove signers so the number is insufficient
        let num_signers_to_drain = insufficient_signers
            .len()
            .saturating_sub(num_signers_to_remove);
        malicious.extend(insufficient_signers.drain(num_signers_to_drain..));

        // Send the SignatureShareRequest message to all signers and share their responses with the coordinator and signers
        let (outbound_messages, operation_results) = feedback_messages(
            &mut insufficient_coordinators,
            &mut insufficient_signers,
            &outbound_messages,
        );
        assert!(outbound_messages.is_empty());
        assert!(operation_results.is_empty());

        for coordinator in &insufficient_coordinators {
            assert_eq!(coordinator.state, State::SigShareGather(signature_type));
        }

        let (outbound_message, operation_result) = force_timeout(&mut insufficient_coordinators);

        assert!(outbound_message.is_none());
        assert!(operation_result.is_some());
        assert_eq!(
            insufficient_coordinators.first_mut().unwrap().state,
            State::SigShareGather(signature_type)
        );
        assert!(
            matches!(
                operation_result.unwrap(),
                OperationResult::SignError(SignError::InsufficientSigners(_))
            ),
            "Expected OperationResult::SignError(SignError::InsufficientSigners)"
        );
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn multiple_nonce_request_messages_sign_v1() {
        multiple_nonce_request_messages::<v1::Aggregator, v1::Signer>();
    }

    #[test]
    fn multiple_nonce_request_messages_sign_v2() {
        multiple_nonce_request_messages::<v2::Aggregator, v2::Signer>();
    }

    fn multiple_nonce_request_messages<Aggregator: AggregatorTrait, Signer: SignerTrait>() {
        let num_signers = 12;
        let keys_per_signer = 1;
        let (mut coordinators, mut signers) =
            all_signers_dkg::<Aggregator, Signer>(num_signers, keys_per_signer);

        // Start a signing round
        let orig_msg = "It was many and many a year ago, in a kingdom by the sea"
            .as_bytes()
            .to_vec();
        let signature_type = SignatureType::Frost;
        let message = coordinators
            .first_mut()
            .unwrap()
            .start_signing_round(&orig_msg, signature_type, None)
            .unwrap();

        let mut alt_packet = message.clone();
        assert_eq!(
            coordinators.first().unwrap().state,
            State::NonceGather(signature_type)
        );

        // Send the original message to the first 1/4 of the signers and gather responses by sharing with the rest of the signers and the coordinators
        let signers_len = signers.len();
        let (outbound_messages, operation_results) = feedback_messages(
            &mut coordinators,
            &mut signers[0..signers_len / 4],
            &[message],
        );

        let alt_message = "It was many and many a year ago, in a kingdom by the hill"
            .as_bytes()
            .to_vec();
        let Message::NonceRequest(nonce_request) = &mut alt_packet.msg else {
            panic!("Expected NonceRequest message");
        };
        nonce_request.message = alt_message.clone();

        // Send the alternative message to the last 3/4 of signers and gather responses by sharing with the rest of the signers and the coordinators
        let (alt_outbound_messages, alt_operation_results) = feedback_messages(
            &mut coordinators,
            &mut signers[signers_len / 4..],
            &[alt_packet],
        );

        assert!(operation_results.is_empty());
        assert!(alt_operation_results.is_empty());
        for coordinator in &coordinators {
            assert_eq!(coordinator.state, State::SigShareGather(signature_type));
        }
        // Assert that the first 1/4 signers did not receive a result
        assert!(outbound_messages.is_empty());
        assert_eq!(alt_outbound_messages.len(), 1);
        assert!(
            matches!(
                &alt_outbound_messages[0].msg,
                Message::SignatureShareRequest(_)
            ),
            "Expected SignatureShareRequest message"
        );

        // Send the SignatureShareRequest message to all signers and share their responses with the coordinator and signers
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &alt_outbound_messages);
        assert!(outbound_messages.is_empty());
        assert_eq!(operation_results.len(), 1);
        let OperationResult::Sign(sig) = &operation_results[0] else {
            panic!("Expected Signature Operation result");
        };
        // Verify that the winning message was the alternative message that had majority vote
        assert!(sig.verify(
            &coordinators
                .first()
                .unwrap()
                .get_aggregate_public_key()
                .expect("No aggregate public key set!"),
            &alt_message
        ));

        for coordinator in &coordinators {
            assert_eq!(coordinator.state, State::Idle);
        }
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
        let (mut coordinators, _) = run_dkg::<FireCoordinator<Aggregator>, Signer>(3, 10);
        for coordinator in &mut coordinators {
            let id: u64 = 10;
            let old_id = id - 1;
            coordinator.current_dkg_id = id;
            coordinator.current_sign_id = id;
            coordinator.current_sign_iter_id = id;
            let key_dkg_id = coordinator.key.as_ref().unwrap().dkg_id;
            // Attempt to start an old DKG round
            let (packets, results) = coordinator
                .process(&Packet {
                    version: WIRE_VERSION,
                    sig: vec![],
                    msg: Message::DkgBegin(DkgBegin {
                        dkg_id: old_id,
                        key_dkg_id: None,
                    }),
                })
                .unwrap();
            assert!(packets.is_none());
            assert!(results.is_none());
            assert_eq!(coordinator.state, State::Idle);
            assert_eq!(coordinator.current_dkg_id, id);

            // Attempt to start the same DKG round
            let (packets, results) = coordinator
                .process(&Packet {
                    version: WIRE_VERSION,
                    sig: vec![],
                    msg: Message::DkgBegin(DkgBegin {
                        dkg_id: id,
                        key_dkg_id: None,
                    }),
                })
                .unwrap();
            assert!(packets.is_none());
            assert!(results.is_none());
            assert_eq!(coordinator.state, State::Idle);
            assert_eq!(coordinator.current_dkg_id, id);

            // Attempt to start an old Sign round
            let (packets, results) = coordinator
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
            assert!(packets.is_none());
            assert!(results.is_none());
            assert_eq!(coordinator.state, State::Idle);
            assert_eq!(coordinator.current_sign_id, id);

            // Attempt to start the same Sign round
            let (packets, results) = coordinator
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
            assert!(packets.is_none());
            assert!(results.is_none());
            assert_eq!(coordinator.state, State::Idle);
            assert_eq!(coordinator.current_sign_id, id);
        }
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn gen_nonces_v1() {
        gen_nonces::<FireCoordinator<v1::Aggregator>, v1::Signer>(5, 1);
    }

    #[test]
    fn gen_nonces_v2() {
        gen_nonces::<FireCoordinator<v2::Aggregator>, v2::Signer>(5, 1);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn bad_signature_share_request_v1() {
        bad_signature_share_request::<FireCoordinator<v1::Aggregator>, v1::Signer>(5, 2);
    }

    #[test]
    fn bad_signature_share_request_v2() {
        bad_signature_share_request::<FireCoordinator<v2::Aggregator>, v2::Signer>(5, 2);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn invalid_nonce_v1() {
        invalid_nonce::<FireCoordinator<v1::Aggregator>, v1::Signer>(5, 2);
    }

    #[test]
    fn invalid_nonce_v2() {
        invalid_nonce::<FireCoordinator<v2::Aggregator>, v2::Signer>(5, 2);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn one_signer_bad_threshold_v1() {
        one_signer_bad_threshold::<v1::Aggregator, v1::Signer>();
    }

    #[test]
    fn one_signer_bad_threshold_v2() {
        one_signer_bad_threshold::<v2::Aggregator, v2::Signer>();
    }

    fn one_signer_bad_threshold<Aggregator: AggregatorTrait, SignerType: SignerTrait>() {
        let mut rng = OsRng;
        let (mut coordinators, mut signers) =
            setup::<FireCoordinator<Aggregator>, SignerType>(10, 1);

        // persist one signer, change the threshold, reset polys
        let mut state = signers[0].save();

        state.threshold -= 1;
        state.signer.threshold -= 1;

        signers[0] = Signer::<SignerType>::load(&state).unwrap();

        signers[0].signer.reset_polys(&mut rng);

        // We have started a dkg round
        let message = coordinators
            .first_mut()
            .unwrap()
            .start_dkg_round(None)
            .unwrap();
        assert!(coordinators
            .first_mut()
            .unwrap()
            .get_aggregate_public_key()
            .is_none());
        assert_eq!(
            coordinators.first_mut().unwrap().get_state(),
            State::DkgPublicGather
        );

        // Send the DKG Begin message to all signers and gather responses by sharing with all other signers and coordinator
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &[message]);
        assert!(operation_results.is_empty());
        for coordinator in coordinators.iter() {
            assert_eq!(coordinator.get_state(), State::DkgPublicSharesDoneGather);
        }

        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(&outbound_messages[0].msg, Message::DkgPublicSharesDone(_)),
            "Expected DkgPublicSharesDone message"
        );

        // Send DkgPublicSharesDone to signers and collect their acks back to the coordinator
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
        assert!(operation_results.is_empty());
        for coordinator in coordinators.iter() {
            assert_eq!(coordinator.get_state(), State::DkgPrivateGather);
        }

        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(outbound_messages[0].msg, Message::DkgPrivateBegin(_)),
            "Expected DkgPrivateBegin message"
        );

        // Send the DKG Private Begin message to all signers and share their responses with the coordinator and signers
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
        assert!(operation_results.is_empty());
        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(outbound_messages[0].msg, Message::DkgPrivateSharesDone(_)),
            "Expected DkgPrivateSharesDone message"
        );

        // Send DkgPrivateSharesDone to signers and collect their acks back to the coordinator
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
        assert!(operation_results.is_empty());
        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(outbound_messages[0].msg, Message::DkgEndBegin(_)),
            "Expected DkgEndBegin message"
        );

        // Send the DkgEndBegin message to all signers and share their responses with the coordinator and signers
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
        assert!(outbound_messages.is_empty());
        assert_eq!(operation_results.len(), 1);
        let OperationResult::DkgError(DkgError::DkgEndFailure {
            reported_failures,
            malicious_signers,
        }) = &operation_results[0]
        else {
            panic!(
                "Expected OperationResult::DkgError(DkgError::DkgEndFailure), got {:?}",
                operation_results[0]
            );
        };
        for i in 1..10 {
            match reported_failures.get(&i) {
                Some(DkgFailure::BadPublicShares(set)) => {
                    if set.len() != 1 {
                        panic!("signer {i} should have reported a single BadPublicShares");
                    } else if !set.contains(&0) {
                        panic!("signer {i} should have reported BadPublicShares from signer 0");
                    }
                }
                Some(failure) => {
                    panic!("signer {i} should have reported BadPublicShares, instead reported {failure:?}");
                }
                None => {
                    panic!("signer {i} should have reported BadPublicShares");
                }
            }
        }

        match reported_failures.get(&0) {
            Some(DkgFailure::BadPublicShares(set)) => {
                if set.len() != 9 {
                    panic!("signer 0 should have reported BadPublicShares from all others");
                } else if set.contains(&0) {
                    panic!("signer 0 should not have reported BadPublicShares from signer 0");
                }
            }
            Some(failure) => {
                panic!(
                    "signer 0 should have reported BadPublicShares, instead reported {failure:?}"
                );
            }
            None => {
                panic!("signer 0 should have reported BadPublicShares");
            }
        }

        if !malicious_signers.len() == 1 || !malicious_signers.contains(&0) {
            panic!(
                "Coordinator should have marked signer 0 as malicious, instead marked {malicious_signers:?}",
            );
        }
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn bad_dkg_threshold_v1() {
        bad_dkg_threshold::<v1::Aggregator, v1::Signer>();
    }

    #[test]
    fn bad_dkg_threshold_v2() {
        bad_dkg_threshold::<v2::Aggregator, v2::Signer>();
    }

    fn bad_dkg_threshold<Aggregator: AggregatorTrait, SignerType: SignerTrait>() {
        let (mut coordinators, mut signers) =
            setup::<FireCoordinator<Aggregator>, SignerType>(10, 1);

        // We have started a dkg round
        let message = coordinators
            .first_mut()
            .unwrap()
            .start_dkg_round(None)
            .unwrap();
        assert!(coordinators
            .first_mut()
            .unwrap()
            .get_aggregate_public_key()
            .is_none());
        assert_eq!(
            coordinators.first_mut().unwrap().get_state(),
            State::DkgPublicGather
        );

        // Send the DKG Begin message to all signers and gather responses by sharing with all other signers and coordinator
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &[message]);
        assert!(operation_results.is_empty());
        for coordinator in coordinators.iter() {
            assert_eq!(coordinator.get_state(), State::DkgPublicSharesDoneGather);
        }

        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(&outbound_messages[0].msg, Message::DkgPublicSharesDone(_)),
            "Expected DkgPublicSharesDone message"
        );

        // Send DkgPublicSharesDone to signers and collect their acks back to the coordinator
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
        assert!(operation_results.is_empty());
        for coordinator in coordinators.iter() {
            assert_eq!(coordinator.get_state(), State::DkgPrivateGather);
        }

        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(outbound_messages[0].msg, Message::DkgPrivateBegin(_)),
            "Expected DkgPrivateBegin message"
        );

        // Send the DKG Private Begin message to all signers and share their responses with the coordinator and signers
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
        assert!(operation_results.is_empty());
        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(&outbound_messages[0].msg, Message::DkgPrivateSharesDone(_)),
            "Expected DkgPrivateSharesDone message"
        );

        // Send DkgPrivateSharesDone to signers and collect their acks back to the coordinator
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
        assert!(operation_results.is_empty());
        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(&outbound_messages[0].msg, Message::DkgEndBegin(_)),
            "Expected DkgEndBegin message"
        );

        // alter the DkgEndBegin message
        let mut packet = outbound_messages[0].clone();
        if let Message::DkgEndBegin(ref mut dkg_end_begin) = packet.msg {
            dkg_end_begin.signer_ids = vec![0u32];
        }

        // Send the DkgEndBegin message to all signers and share their responses with the coordinator and signers
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &[packet]);
        assert!(outbound_messages.is_empty());
        assert_eq!(operation_results.len(), 1);
        let OperationResult::DkgError(DkgError::DkgEndFailure {
            reported_failures, ..
        }) = &operation_results[0]
        else {
            panic!("Expected DkgEndFailure got {:?}", operation_results[0]);
        };
        for (signer_id, failure) in reported_failures {
            assert!(
                matches!(failure, DkgFailure::Threshold),
                "{signer_id} had wrong failure {failure:?}"
            );
        }
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn empty_public_shares_v1() {
        empty_public_shares::<FireCoordinator<v1::Aggregator>, v1::Signer>(5, 2);
    }

    #[test]
    fn empty_public_shares_v2() {
        empty_public_shares::<FireCoordinator<v2::Aggregator>, v2::Signer>(5, 2);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn empty_private_shares_v1() {
        empty_private_shares::<FireCoordinator<v1::Aggregator>, v1::Signer>(5, 2);
    }

    #[test]
    fn empty_private_shares_v2() {
        empty_private_shares::<FireCoordinator<v2::Aggregator>, v2::Signer>(5, 2);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn verify_packet_sigs_v1() {
        verify_packet_sigs::<FireCoordinator<v1::Aggregator>, v1::Signer>();
    }

    #[test]
    fn verify_packet_sigs_v2() {
        verify_packet_sigs::<FireCoordinator<v2::Aggregator>, v2::Signer>();
    }

    #[test]
    fn bad_message_private_key_v2() {
        bad_message_private_key::<FireCoordinator<v2::Aggregator>>();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn another_version_is_refused_v1() {
        another_version_is_refused::<FireCoordinator<v1::Aggregator>, v1::Signer>();
    }

    #[test]
    fn another_version_is_refused_v2() {
        another_version_is_refused::<FireCoordinator<v2::Aggregator>, v2::Signer>();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn btc_sign_verify_v1() {
        btc_sign_verify::<FireCoordinator<v1::Aggregator>, v1::Signer>(5, 2);
    }

    #[test]
    fn btc_sign_verify_v2() {
        btc_sign_verify::<FireCoordinator<v2::Aggregator>, v2::Signer>(5, 2);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn equivocating_public_shares_v1() {
        equivocating_public_shares::<FireCoordinator<v1::Aggregator>, v1::Signer>(4, 2);
    }

    #[test]
    fn equivocating_public_shares_v2() {
        equivocating_public_shares::<FireCoordinator<v2::Aggregator>, v2::Signer>(4, 2);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn equivocating_public_shares_to_coordinator_v1() {
        crate::state_machine::coordinator::test::equivocating_public_shares_to_coordinator::<
            FireCoordinator<v1::Aggregator>,
            v1::Signer,
        >(4, 2);
    }

    #[test]
    fn equivocating_public_shares_to_coordinator_v2() {
        crate::state_machine::coordinator::test::equivocating_public_shares_to_coordinator::<
            FireCoordinator<v2::Aggregator>,
            v2::Signer,
        >(4, 2);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn private_begin_digest_mismatch_v1() {
        private_begin_digest_mismatch::<FireCoordinator<v1::Aggregator>, v1::Signer>(4, 2);
    }

    #[test]
    fn private_begin_digest_mismatch_v2() {
        private_begin_digest_mismatch::<FireCoordinator<v2::Aggregator>, v2::Signer>(4, 2);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn equivocating_private_shares_v1() {
        equivocating_private_shares::<FireCoordinator<v1::Aggregator>, v1::Signer>(4, 2);
    }

    #[test]
    fn equivocating_private_shares_v2() {
        equivocating_private_shares::<FireCoordinator<v2::Aggregator>, v2::Signer>(4, 2);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn end_begin_digest_mismatch_v1() {
        end_begin_digest_mismatch::<FireCoordinator<v1::Aggregator>, v1::Signer>(4, 2);
    }

    #[test]
    fn end_begin_digest_mismatch_v2() {
        end_begin_digest_mismatch::<FireCoordinator<v2::Aggregator>, v2::Signer>(4, 2);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn sign_request_with_wrong_key_ids_v1() {
        sign_request_with_wrong_key_ids::<FireCoordinator<v1::Aggregator>, v1::Signer>(4, 2);
    }

    #[test]
    fn sign_request_with_wrong_key_ids_v2() {
        sign_request_with_wrong_key_ids::<FireCoordinator<v2::Aggregator>, v2::Signer>(4, 2);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn v1_abort_inputs_are_refused_v1() {
        let name = module_path!().split_once("::").unwrap().1;
        crate::state_machine::coordinator::test::in_subprocess(
            &format!("{name}::v1_abort_inputs_are_refused_v1"),
            || {
                crate::state_machine::coordinator::test::v1_abort_inputs_are_refused::<
                    FireCoordinator<v1::Aggregator>,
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
                    FireCoordinator<v2::Aggregator>,
                    v2::Signer,
                >(4, 2)
            },
        );
    }

    /// The key shares must be summed over the accepted set and nothing else.
    ///
    /// A signer whose DkgPrivateShares reach the other signers but not the coordinator is left out
    /// of the accepted set when the coordinator stops waiting for it.  The other signers have
    /// already decrypted its shares by then.  If they sum them, the round "succeeds" with key
    /// shares that do not match the group key: nothing can be signed, and the share check blames
    /// the honest signers.
    ///
    /// With `undecryptable` the late shares are also corrupt.  A signer outside the accepted set
    /// must not be able to fail the round that way either: the coordinator holds no shares from
    /// it, so it marks whoever reports them as malicious.
    fn late_private_shares_stay_out_of_the_key<
        Aggregator: AggregatorTrait,
        SignerType: SignerTrait,
    >(
        undecryptable: bool,
    ) {
        // No timeouts are configured.  The one this test needs is forced below, so nothing here
        // depends on how long the signers take.
        let (mut coordinators, mut signers) =
            setup::<FireCoordinator<Aggregator>, SignerType>(10, 2);
        coordinators.truncate(1);
        let mut rng = OsRng;
        let late: u32 = 9;

        let begin = coordinators[0].start_dkg_round(None).unwrap();
        let (outbound, results) = feedback_messages(&mut coordinators, &mut signers, &[begin]);
        assert!(results.is_empty(), "{results:?}");
        assert_eq!(outbound.len(), 1);
        assert!(matches!(outbound[0].msg, Message::DkgPublicSharesDone(_)));
        let (outbound, results) = feedback_messages(&mut coordinators, &mut signers, &outbound);
        assert!(results.is_empty(), "{results:?}");
        assert_eq!(outbound.len(), 1);
        assert!(matches!(outbound[0].msg, Message::DkgPrivateBegin(_)));
        let private_begin = outbound[0].clone();

        // Every signer answers DkgPrivateBegin with its DkgPrivateShares
        let mut share_packets = Vec::new();
        for signer in signers.iter_mut() {
            share_packets.extend(
                signer
                    .process_inbound_messages(from_ref(&private_begin), &mut rng)
                    .unwrap(),
            );
        }
        assert_eq!(share_packets.len(), signers.len());
        let is_late = |packet: &Packet| matches!(&packet.msg, Message::DkgPrivateShares(m) if m.signer_id == late);

        // All of them reach every signer, the late signer's included
        for signer in signers.iter_mut() {
            for packet in &share_packets {
                let mut packet = packet.clone();
                if undecryptable && is_late(&packet) {
                    if let Message::DkgPrivateShares(ref mut shares) = packet.msg {
                        for (_party_id, encrypted) in shares.shares.iter_mut() {
                            for bytes in encrypted.values_mut() {
                                // flip a bit of the ciphertext so that it no longer authenticates
                                *bytes.last_mut().unwrap() ^= 1;
                            }
                        }
                    }
                }
                let outbound = signer
                    .process_inbound_messages(from_ref(&packet), &mut rng)
                    .unwrap();
                assert!(outbound.is_empty());
            }
        }
        // Without these the test would pass for the wrong reason
        for signer in signers.iter().filter(|s| s.signer_id != late) {
            assert!(
                signer.dkg_private_shares.contains_key(&late),
                "the late signer's shares must have reached signer {}",
                signer.signer_id
            );
            assert_eq!(
                signer.invalid_private_shares.contains_key(&late),
                undecryptable,
                "signer {} must hold an invalid share from the late signer exactly when its shares were corrupted",
                signer.signer_id
            );
        }

        // But the coordinator never sees the late signer's shares
        for packet in share_packets.iter().filter(|packet| !is_late(packet)) {
            let (outbound, result) = coordinators[0].process(packet).unwrap();
            assert!(outbound.is_none() && result.is_none());
        }
        assert_eq!(coordinators[0].state, State::DkgPrivateGather);

        // The coordinator stops waiting.  The timeout is switched on only for this one call.
        coordinators[0].config.dkg_private_timeout = Some(Duration::ZERO);
        let (done, result) = coordinators[0].process_timeout().unwrap();
        coordinators[0].config.dkg_private_timeout = None;
        assert!(result.is_none(), "{result:?}");
        let done = done.expect("dkg_threshold is met without the late signer");
        let Message::DkgPrivateSharesDone(ref done_msg) = done.msg else {
            panic!("expected DkgPrivateSharesDone, got {:?}", done.msg);
        };
        assert_eq!(done_msg.signer_ids.len(), signers.len() - 1);
        assert!(!done_msg.signer_ids.contains(&late));

        // Acks, then DkgEndBegin, then every accepted signer's DkgEnd
        let (outbound, results) = feedback_messages(&mut coordinators, &mut signers, &[done]);
        assert!(results.is_empty(), "{results:?}");
        assert_eq!(outbound.len(), 1);
        assert!(matches!(outbound[0].msg, Message::DkgEndBegin(_)));
        let (outbound, results) = feedback_messages(&mut coordinators, &mut signers, &outbound);
        assert!(outbound.is_empty());
        let key = match results.as_slice() {
            [OperationResult::Dkg(key)] => *key,
            other => panic!("DKG over the accepted set must complete, got {other:?}"),
        };

        // The key shares the accepted signers hold must be shares of that key
        let msg = b"late private shares";
        let request = coordinators[0]
            .start_signing_round(msg, SignatureType::Frost, None)
            .unwrap();
        let mut pending = vec![request];
        let mut signature = None;
        for _ in 0..4 {
            if pending.is_empty() {
                break;
            }
            let (outbound, results) = feedback_messages(&mut coordinators, &mut signers, &pending);
            for result in results {
                match result {
                    OperationResult::Sign(sig) => signature = Some(sig),
                    other => panic!("signing under the new key failed: {other:?}"),
                }
            }
            pending = outbound;
        }
        let signature = signature.expect("the signing round must produce a signature");
        assert!(signature.verify(&key, msg));
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn late_private_shares_stay_out_of_the_key_v1() {
        late_private_shares_stay_out_of_the_key::<v1::Aggregator, v1::Signer>(false);
    }

    #[test]
    fn late_private_shares_stay_out_of_the_key_v2() {
        late_private_shares_stay_out_of_the_key::<v2::Aggregator, v2::Signer>(false);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn undecryptable_late_private_shares_do_not_fail_dkg_v1() {
        late_private_shares_stay_out_of_the_key::<v1::Aggregator, v1::Signer>(true);
    }

    #[test]
    fn undecryptable_late_private_shares_do_not_fail_dkg_v2() {
        late_private_shares_stay_out_of_the_key::<v2::Aggregator, v2::Signer>(true);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn failed_rekey_keeps_key_v1() {
        crate::state_machine::coordinator::test::failed_rekey_keeps_key::<
            FireCoordinator<v1::Aggregator>,
            v1::Signer,
        >(4, 2);
    }

    #[test]
    fn failed_rekey_keeps_key_v2() {
        crate::state_machine::coordinator::test::failed_rekey_keeps_key::<
            FireCoordinator<v2::Aggregator>,
            v2::Signer,
        >(4, 2);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn failed_compute_secrets_keeps_key_v1() {
        crate::state_machine::coordinator::test::failed_compute_secrets_keeps_key::<
            FireCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn failed_compute_secrets_keeps_key_v2() {
        crate::state_machine::coordinator::test::failed_compute_secrets_keeps_key::<
            FireCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn stuck_rekey_abandoned_by_signing_v1() {
        crate::state_machine::coordinator::test::stuck_rekey_abandoned_by_signing::<
            FireCoordinator<v1::Aggregator>,
            v1::Signer,
        >(4, 2);
    }

    #[test]
    fn stuck_rekey_abandoned_by_signing_v2() {
        crate::state_machine::coordinator::test::stuck_rekey_abandoned_by_signing::<
            FireCoordinator<v2::Aggregator>,
            v2::Signer,
        >(4, 2);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn reset_keeps_key_v1() {
        crate::state_machine::coordinator::test::reset_keeps_key::<
            FireCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn reset_keeps_key_v2() {
        crate::state_machine::coordinator::test::reset_keeps_key::<
            FireCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn repeated_rekey_v1() {
        crate::state_machine::coordinator::test::repeated_rekey::<
            FireCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn repeated_rekey_v2() {
        crate::state_machine::coordinator::test::repeated_rekey::<
            FireCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn dkg_ids_strictly_increase_v1() {
        crate::state_machine::coordinator::test::dkg_ids_strictly_increase::<
            FireCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn dkg_ids_strictly_increase_v2() {
        crate::state_machine::coordinator::test::dkg_ids_strictly_increase::<
            FireCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn restored_key_signs_v1() {
        crate::state_machine::coordinator::test::restored_key_signs::<
            FireCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn restored_key_signs_v2() {
        crate::state_machine::coordinator::test::restored_key_signs::<
            FireCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn split_rounds_keep_the_coordinators_key_v1() {
        crate::state_machine::coordinator::test::split_rounds_keep_the_coordinators_key::<
            FireCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn split_rounds_keep_the_coordinators_key_v2() {
        crate::state_machine::coordinator::test::split_rounds_keep_the_coordinators_key::<
            FireCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn keyless_coordinator_does_not_drop_keys_v1() {
        crate::state_machine::coordinator::test::keyless_coordinator_does_not_drop_keys::<
            FireCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn keyless_coordinator_does_not_drop_keys_v2() {
        crate::state_machine::coordinator::test::keyless_coordinator_does_not_drop_keys::<
            FireCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn replayed_request_keeps_the_newer_key_v1() {
        crate::state_machine::coordinator::test::replayed_request_keeps_the_newer_key::<
            FireCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn replayed_request_keeps_the_newer_key_v2() {
        crate::state_machine::coordinator::test::replayed_request_keeps_the_newer_key::<
            FireCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn replayed_request_does_not_end_a_later_round_v1() {
        crate::state_machine::coordinator::test::replayed_request_does_not_end_a_later_round::<
            FireCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn replayed_request_does_not_end_a_later_round_v2() {
        crate::state_machine::coordinator::test::replayed_request_does_not_end_a_later_round::<
            FireCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn signing_round_is_bound_to_its_key_v1() {
        crate::state_machine::coordinator::test::signing_round_is_bound_to_its_key::<
            FireCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn signing_round_is_bound_to_its_key_v2() {
        crate::state_machine::coordinator::test::signing_round_is_bound_to_its_key::<
            FireCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn duplicate_request_keeps_the_nonces_v1() {
        crate::state_machine::coordinator::test::duplicate_request_keeps_the_nonces::<
            FireCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn duplicate_request_keeps_the_nonces_v2() {
        crate::state_machine::coordinator::test::duplicate_request_keeps_the_nonces::<
            FireCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn sign_ids_strictly_increase_v1() {
        crate::state_machine::coordinator::test::sign_ids_strictly_increase::<
            FireCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn sign_ids_strictly_increase_v2() {
        crate::state_machine::coordinator::test::sign_ids_strictly_increase::<
            FireCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn stale_sign_id_does_not_end_a_dkg_round_v1() {
        crate::state_machine::coordinator::test::stale_sign_id_does_not_end_a_dkg_round::<
            FireCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn stale_sign_id_does_not_end_a_dkg_round_v2() {
        crate::state_machine::coordinator::test::stale_sign_id_does_not_end_a_dkg_round::<
            FireCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn signing_rounds_are_counted_per_key_v1() {
        crate::state_machine::coordinator::test::signing_rounds_are_counted_per_key::<
            FireCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn signing_rounds_are_counted_per_key_v2() {
        crate::state_machine::coordinator::test::signing_rounds_are_counted_per_key::<
            FireCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn new_signer_joins_a_dkg_round_v1() {
        crate::state_machine::coordinator::test::new_signer_joins_a_dkg_round::<
            FireCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn new_signer_joins_a_dkg_round_v2() {
        crate::state_machine::coordinator::test::new_signer_joins_a_dkg_round::<
            FireCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn shares_for_another_round_are_ignored_v1() {
        crate::state_machine::coordinator::test::shares_for_another_round_are_ignored::<
            FireCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn shares_for_another_round_are_ignored_v2() {
        crate::state_machine::coordinator::test::shares_for_another_round_are_ignored::<
            FireCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn late_share_from_before_a_retry_v1() {
        late_share_from_before_a_retry::<v1::Aggregator, v1::Signer>();
    }

    #[test]
    fn late_share_from_before_a_retry_v2() {
        late_share_from_before_a_retry::<v2::Aggregator, v2::Signer>();
    }

    /// FIRE retries a signing round under the same `sign_id`.  A share from the first iteration
    /// that arrives in the second does not take the place of the signer's new one.
    fn late_share_from_before_a_retry<Aggregator: AggregatorTrait, SignerType: SignerTrait>() {
        let (mut coordinators, mut signers) =
            run_dkg::<FireCoordinator<Aggregator>, SignerType>(5, 2);
        coordinators.truncate(1);
        let mut rng = OsRng;
        let mut ask = |signers: &mut [Signer<SignerType>], request: &Packet| -> Vec<Packet> {
            signers
                .iter_mut()
                .flat_map(|signer| {
                    signer
                        .process_inbound_messages(std::slice::from_ref(request), &mut rng)
                        .unwrap()
                })
                .collect()
        };
        let gather_nonces = |coordinator: &mut FireCoordinator<Aggregator>, packets: &[Packet]| {
            packets
                .iter()
                .find_map(|packet| coordinator.process(packet).unwrap().0)
                .expect("a SignatureShareRequest")
        };

        // one of the chosen signers does not send its share
        let request = coordinators[0]
            .start_signing_round(b"retry", SignatureType::Frost, None)
            .unwrap();
        let nonces = ask(&mut signers, &request);
        let share_request = gather_nonces(&mut coordinators[0], &nonces);
        let late = ask(&mut signers, &share_request);
        for share in &late[1..] {
            assert!(coordinators[0].process(share).unwrap().1.is_none());
        }
        let (retry, result) = force_timeout(&mut coordinators);
        assert!(result.is_none(), "{result:?}");
        let retry = retry.expect("a NonceRequest");
        let (Message::NonceRequest(first), Message::NonceRequest(second)) =
            (&request.msg, &retry.msg)
        else {
            panic!("expected NonceRequests");
        };
        assert_eq!(second.sign_id, first.sign_id);
        assert_eq!(second.sign_iter_id, first.sign_iter_id + 1);

        // in the second iteration the first shares arrive again, before the new ones
        let nonces = ask(&mut signers, &retry);
        assert_eq!(nonces.len(), signers.len());
        let share_request = gather_nonces(&mut coordinators[0], &nonces);
        let mut results = vec![];
        for share in late.iter().chain(&ask(&mut signers, &share_request)) {
            results.extend(coordinators[0].process(share).unwrap().1);
        }
        assert!(
            matches!(results.as_slice(), [OperationResult::Sign(_)]),
            "{results:?}"
        );
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn missed_request_ends_a_later_round_once_v1() {
        crate::state_machine::coordinator::test::missed_request_ends_a_later_round_once::<
            FireCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn missed_request_ends_a_later_round_once_v2() {
        crate::state_machine::coordinator::test::missed_request_ends_a_later_round_once::<
            FireCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn recovery_from_a_very_high_sign_id_v1() {
        crate::state_machine::coordinator::test::recovery_from_a_very_high_sign_id::<
            FireCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn recovery_from_a_very_high_sign_id_v2() {
        crate::state_machine::coordinator::test::recovery_from_a_very_high_sign_id::<
            FireCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn signers_given_a_key_v1() {
        crate::state_machine::coordinator::test::signers_given_a_key::<
            FireCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn signers_given_a_key_v2() {
        crate::state_machine::coordinator::test::signers_given_a_key::<
            FireCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn wrong_nonce_count_excludes_the_signer_v1() {
        crate::state_machine::coordinator::test::wrong_nonce_count_excludes_the_signer::<
            FireCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn wrong_nonce_count_excludes_the_signer_v2() {
        crate::state_machine::coordinator::test::wrong_nonce_count_excludes_the_signer::<
            FireCoordinator<v2::Aggregator>,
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
            run_dkg::<FireCoordinator<Aggregator>, SignerType>(5, 2);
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

    #[test]
    #[cfg(feature = "with_v1")]
    fn proper_shares_after_refused_ones_are_accepted_v1() {
        proper_shares_after_refused_ones_are_accepted::<v1::Aggregator, v1::Signer>();
    }

    #[test]
    fn proper_shares_after_refused_ones_are_accepted_v2() {
        proper_shares_after_refused_ones_are_accepted::<v2::Aggregator, v2::Signer>();
    }

    /// Refused shares are not held against their sender: its proper message is still accepted
    fn proper_shares_after_refused_ones_are_accepted<
        Aggregator: AggregatorTrait,
        SignerType: SignerTrait,
    >() {
        use crate::state_machine::coordinator::test::{feedback_mutated_messages, REFUSED_SHARES};
        for (name, _, tamper) in REFUSED_SHARES {
            let (mut coordinators, mut signers) =
                setup::<FireCoordinator<Aggregator>, SignerType>(5, 2);
            coordinators.truncate(1);
            let mut pending = vec![coordinators[0].start_dkg_round(None).unwrap()];
            let mut results = vec![];
            while !pending.is_empty() && results.is_empty() {
                let (next, new_results) = feedback_mutated_messages(
                    &mut coordinators,
                    &mut signers,
                    &pending,
                    |signer, packets| {
                        // signer 0 sends the changed message first, and then the proper one
                        let mut all = vec![];
                        for packet in packets {
                            let mut changed = packet.clone();
                            tamper(&mut changed.msg);
                            if signer.signer_id == 0 && changed.msg != packet.msg {
                                all.push(changed);
                            }
                            all.push(packet);
                        }
                        all
                    },
                );
                pending = next;
                results = new_results;
            }
            assert!(
                matches!(results.as_slice(), [OperationResult::Dkg(_)]),
                "{name}: {results:?}"
            );
            assert_eq!(coordinators[0].get_key().unwrap().signer_ids.len(), 5);
        }
    }

    /// One signer that sends shares which the other signers ignore does not stop the round: it
    /// goes on without that signer after the timeout, and the others get a key and sign
    fn shares_the_signers_ignore_are_refused<
        Aggregator: AggregatorTrait,
        SignerType: SignerTrait,
    >() {
        use crate::state_machine::coordinator::test::{drive_with_tamper, REFUSED_SHARES};
        for (name, public, tamper) in REFUSED_SHARES {
            let (mut coordinators, mut signers) =
                setup::<FireCoordinator<Aggregator>, SignerType>(5, 2);
            coordinators.truncate(1);
            let threshold = coordinators[0].config.threshold;
            coordinators[0].config.dkg_threshold = threshold;
            for signer in signers.iter_mut() {
                signer.dkg_threshold = threshold;
            }

            let start = coordinators[0].start_dkg_round(None).unwrap();
            let results = drive_with_tamper(&mut coordinators, &mut signers, &[start], tamper);
            assert!(results.is_empty(), "{name}: {results:?}");
            // only that signer is waited for
            let expected = if public {
                State::DkgPublicGather
            } else {
                State::DkgPrivateGather
            };
            assert_eq!(coordinators[0].state, expected, "{name}");
            assert_eq!(
                coordinators[0].dkg_wait_signer_ids,
                HashSet::from([0]),
                "{name}"
            );

            let (next, result) = force_timeout(&mut coordinators);
            assert!(result.is_none(), "{name}: {result:?}");
            let results =
                drive_with_tamper(&mut coordinators, &mut signers, &[next.unwrap()], tamper);
            assert!(
                matches!(results.as_slice(), [OperationResult::Dkg(_)]),
                "{name}: {results:?}"
            );
            let key = coordinators[0].get_key().unwrap();
            assert_eq!(key.signer_ids, HashSet::from([1, 2, 3, 4]), "{name}");
            crate::state_machine::coordinator::test::run_sign(
                &mut coordinators,
                &mut signers,
                b"without signer 0",
                SignatureType::Frost,
            );
        }
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn finished_round_leaves_signers_nothing_v1() {
        crate::state_machine::coordinator::test::finished_round_leaves_signers_nothing::<
            FireCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn finished_round_leaves_signers_nothing_v2() {
        crate::state_machine::coordinator::test::finished_round_leaves_signers_nothing::<
            FireCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn old_dkg_end_begin_does_not_end_a_later_round_v1() {
        crate::state_machine::coordinator::test::old_dkg_end_begin_does_not_end_a_later_round::<
            FireCoordinator<v1::Aggregator>,
            v1::Signer,
        >();
    }

    #[test]
    fn old_dkg_end_begin_does_not_end_a_later_round_v2() {
        crate::state_machine::coordinator::test::old_dkg_end_begin_does_not_end_a_later_round::<
            FireCoordinator<v2::Aggregator>,
            v2::Signer,
        >();
    }

    /// What a signer does wrong with its signature shares
    #[derive(Clone, Copy, Debug, PartialEq)]
    enum BadShares {
        /// A share that doesn't verify
        Value,
        /// A share that leaves out one of the signer's key IDs
        KeyIds,
        /// A share under the ID of another signer's party
        PartyId,
        /// The right shares in another order, or one of them twice
        Order,
        /// No answer at all
        Silent,
    }

    impl BadShares {
        /// Whether the coordinators can tell from the response alone that it is wrong
        fn is_refused_at_receipt(self) -> bool {
            matches!(self, Self::KeyIds | Self::PartyId | Self::Order)
        }
    }

    /// The signers a `SignatureShareRequest` asks, and the first party of each
    fn asked_for_shares<Aggregator: AggregatorTrait>(packet: &Packet) -> Vec<(u32, u32)> {
        let Message::SignatureShareRequest(request) = &packet.msg else {
            panic!("expected a SignatureShareRequest, got {:?}", packet.msg);
        };
        request
            .nonce_responses
            .iter()
            .map(|response| {
                let party_ids = Aggregator::nonce_party_ids(response.signer_id, &response.key_ids);
                (response.signer_id, party_ids[0])
            })
            .collect()
    }

    /// Run a signing round up to the signature shares, with each of `bad_signers` doing `fault`,
    /// and return the results of the round so far
    fn sign_with_bad_shares<Aggregator: AggregatorTrait, SignerType: SignerTrait>(
        coordinators: &mut [FireCoordinator<Aggregator>],
        signers: &mut [Signer<SignerType>],
        request: Packet,
        bad_signers: &[u32],
        fault: BadShares,
    ) -> Vec<OperationResult> {
        let (share_requests, results) = feedback_messages(coordinators, signers, &[request]);
        assert!(results.is_empty(), "{results:?}");
        let asked = asked_for_shares::<Aggregator>(&share_requests[0]);
        for bad in bad_signers {
            assert!(asked.iter().any(|(signer_id, _)| signer_id == bad));
        }
        // a party of a signer that takes part and does nothing wrong
        let (_, honest_party) = *asked
            .iter()
            .find(|(signer_id, _)| !bad_signers.contains(signer_id))
            .expect("an honest signer was asked");

        let (outbound, results) =
            feedback_mutated_messages(coordinators, signers, &share_requests, |signer, packets| {
                if !bad_signers.contains(&signer.signer_id) {
                    return packets;
                }
                let mut sent = vec![];
                for mut packet in packets {
                    let Message::SignatureShareResponse(response) = &mut packet.msg else {
                        sent.push(packet);
                        continue;
                    };
                    let shares = &mut response.signature_shares;
                    match fault {
                        BadShares::Value => shares[0].z_i += Scalar::from(1),
                        BadShares::KeyIds => {
                            shares.last_mut().unwrap().key_ids.pop();
                        }
                        BadShares::PartyId => shares[0].id = honest_party,
                        BadShares::Order if shares.len() > 1 => shares.reverse(),
                        BadShares::Order => shares.push(shares[0].clone()),
                        BadShares::Silent => continue,
                    }
                    sent.push(packet);
                }
                sent
            });
        assert!(outbound.is_empty(), "{outbound:?}");
        results
    }

    /// The first party of `signer_id`
    fn first_party_of<Aggregator: AggregatorTrait>(
        coordinator: &FireCoordinator<Aggregator>,
        signer_id: u32,
    ) -> u32 {
        let key_ids = &coordinator.config.public_keys.signer_key_ids[&signer_id];
        let mut key_ids: Vec<u32> = key_ids.iter().copied().collect();
        key_ids.sort_unstable();
        Aggregator::nonce_party_ids(signer_id, &key_ids)[0]
    }

    /// Every coordinator has marked exactly `marked`
    fn assert_marked<Aggregator: AggregatorTrait>(
        coordinators: &[FireCoordinator<Aggregator>],
        marked: &[u32],
        what: &str,
    ) {
        let marked: HashSet<u32> = marked.iter().copied().collect();
        for coordinator in coordinators {
            assert_eq!(coordinator.malicious_signer_ids, marked, "{what}");
        }
    }

    /// A signature share response that is wrong in itself gets its sender marked, is reported
    /// once, and the next iteration signs without that signer.  A share that only fails to verify
    /// is reported and marks nobody.  No other signer is ever marked, also not the one whose party
    /// a share was sent under.
    fn refused_share_response_marks_its_sender<
        Aggregator: AggregatorTrait,
        SignerType: SignerTrait,
    >() {
        let msg = b"It was many and many a year ago";
        let faults = [
            BadShares::Value,
            BadShares::KeyIds,
            BadShares::PartyId,
            BadShares::Order,
            BadShares::Silent,
        ];
        // the first signer to answer, and the last
        for bad in [0u32, 3] {
            for fault in faults {
                let what = format!("signer {bad}, {fault:?}");
                let (mut coordinators, mut signers) =
                    run_dkg::<FireCoordinator<Aggregator>, SignerType>(5, 2);
                let key = coordinators[0].get_aggregate_public_key().unwrap();
                let request = coordinators[0]
                    .start_signing_round(msg, SignatureType::Frost, None)
                    .unwrap();

                let results =
                    sign_with_bad_shares(&mut coordinators, &mut signers, request, &[bad], fault);
                match (fault, results.as_slice()) {
                    (BadShares::Silent, []) => {}
                    (
                        BadShares::Value,
                        [OperationResult::SignError(SignError::Coordinator(Error::Aggregator(
                            AggregatorError::BadPartySigs(parties),
                        )))],
                    ) => {
                        // only the share that was changed
                        assert_eq!(*parties, [first_party_of(&coordinators[0], bad)]);
                    }
                    (
                        BadShares::KeyIds | BadShares::PartyId | BadShares::Order,
                        [OperationResult::SignError(SignError::Coordinator(
                            Error::BadKeyIDsForSigner(signer_id),
                        ))],
                    ) => assert_eq!(*signer_id, bad),
                    _ => panic!("{what}: unexpected results {results:?}"),
                }
                let mut marked = vec![];
                if fault.is_refused_at_receipt() {
                    marked.push(bad);
                }
                assert_marked(&coordinators, &marked, &what);
                assert_eq!(
                    coordinators[0].state,
                    State::SigShareGather(SignatureType::Frost)
                );

                // the timeout starts the next iteration, and marks the silent signer
                let (retry, result) = force_timeout(&mut coordinators);
                assert!(result.is_none(), "{what}: {result:?}");
                if fault == BadShares::Silent {
                    marked.push(bad);
                }
                assert_marked(&coordinators, &marked, &what);
                let retry = retry.expect("a new iteration");
                let Message::NonceRequest(nonce_request) = &retry.msg else {
                    panic!("expected a NonceRequest, got {:?}", retry.msg);
                };
                assert_eq!(nonce_request.sign_iter_id, 2);

                // every signer answers properly now, and a marked one is still left out
                let (share_requests, results) =
                    feedback_messages(&mut coordinators, &mut signers, &[retry]);
                assert!(results.is_empty(), "{what}: {results:?}");
                let asked = asked_for_shares::<Aggregator>(&share_requests[0]);
                assert_eq!(
                    asked.iter().any(|(signer_id, _)| *signer_id == bad),
                    marked.is_empty(),
                    "{what}: asked {asked:?}"
                );
                let (_, results) =
                    feedback_messages(&mut coordinators, &mut signers, &share_requests);
                let [OperationResult::Sign(signature)] = results.as_slice() else {
                    panic!("{what}: expected a signature, got {results:?}");
                };
                assert!(signature.verify(&key, msg));
                assert_marked(&coordinators, &marked, &what);
            }
        }
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn refused_share_response_marks_its_sender_v1() {
        refused_share_response_marks_its_sender::<v1::Aggregator, v1::Signer>();
    }

    #[test]
    fn refused_share_response_marks_its_sender_v2() {
        refused_share_response_marks_its_sender::<v2::Aggregator, v2::Signer>();
    }

    /// When refused responses leave too few keys to sign, the timeout says so and names the
    /// signers.  Each refused response is reported once.
    fn refused_share_responses_leave_too_few_signers<
        Aggregator: AggregatorTrait,
        SignerType: SignerTrait,
    >() {
        let (mut coordinators, mut signers) =
            run_dkg::<FireCoordinator<Aggregator>, SignerType>(5, 2);
        let request = coordinators[0]
            .start_signing_round(b"message", SignatureType::Frost, None)
            .unwrap();

        let results = sign_with_bad_shares(
            &mut coordinators,
            &mut signers,
            request,
            &[1, 2],
            BadShares::PartyId,
        );
        let [OperationResult::SignError(SignError::Coordinator(Error::BadKeyIDsForSigner(1))), OperationResult::SignError(SignError::Coordinator(Error::BadKeyIDsForSigner(2)))] =
            results.as_slice()
        else {
            panic!("unexpected results {results:?}");
        };
        assert_marked(&coordinators, &[1, 2], "two refused responses");

        // 6 of 10 keys are left, and 7 are needed
        let (retry, result) = force_timeout(&mut coordinators);
        assert!(retry.is_none(), "{retry:?}");
        let Some(OperationResult::SignError(SignError::InsufficientSigners(mut named))) = result
        else {
            panic!("expected InsufficientSigners, got {result:?}");
        };
        named.sort_unstable();
        assert_eq!(named, [1, 2]);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn refused_share_responses_leave_too_few_signers_v1() {
        refused_share_responses_leave_too_few_signers::<v1::Aggregator, v1::Signer>();
    }

    #[test]
    fn refused_share_responses_leave_too_few_signers_v2() {
        refused_share_responses_leave_too_few_signers::<v2::Aggregator, v2::Signer>();
    }

    /// A coordinator that follows a round another one leads can gather another signing set, when
    /// the nonce responses reach it in another order.  The signers make their shares for the
    /// leader's set, so for the follower they don't verify, or are not the ones it waits for.
    /// Nothing is wrong with any signer, and the follower must mark none of them for a share.
    /// This is why `BadPartySigs` marks nobody.  (yankee found it.)
    fn follower_with_another_signing_set_marks_nobody_for_shares<
        Aggregator: AggregatorTrait,
        SignerType: SignerTrait,
    >() {
        let mut rng = OsRng;
        // signers 0, 1 and 2 hold one key each and signer 3 holds four; five of seven keys sign.
        // So signers 0 and 3 are a signing set, and so are all four.
        let weights = [1u32, 1, 1, 4];
        let (num_signers, num_keys, threshold) = (4u32, 7u32, 5u32);
        let private_keys: Vec<Scalar> = weights.iter().map(|_| Scalar::random(&mut rng)).collect();
        let mut public_keys = crate::state_machine::PublicKeys::default();
        let mut signer_key_ids = vec![];
        let mut next_key_id = 1u32;
        for (signer_id, weight) in (0u32..).zip(weights) {
            let public_key = ecdsa::PublicKey::new(&private_keys[signer_id as usize]).unwrap();
            let key_ids: Vec<u32> = (next_key_id..next_key_id + weight).collect();
            next_key_id += weight;
            public_keys.signers.insert(signer_id, public_key);
            for key_id in &key_ids {
                public_keys.key_ids.insert(*key_id, public_key);
            }
            public_keys
                .signer_key_ids
                .insert(signer_id, key_ids.iter().copied().collect());
            signer_key_ids.push(key_ids);
        }

        // the order in which the nonce responses reach the leader, and the follower
        for (leader_order, follower_order) in [
            ([0u32, 1, 2, 3], [3u32, 0, 1, 2]),
            ([3, 0, 1, 2], [0, 1, 2, 3]),
        ] {
            let mut signers: Vec<Signer<SignerType>> = (0u32..)
                .zip(&signer_key_ids)
                .map(|(signer_id, key_ids)| {
                    let mut signer = Signer::new(
                        threshold,
                        num_keys,
                        num_signers,
                        num_keys,
                        signer_id,
                        key_ids.clone(),
                        private_keys[signer_id as usize],
                        public_keys.clone(),
                        &mut rng,
                    )
                    .unwrap();
                    signer.verify_packet_sigs = false;
                    signer
                })
                .collect();
            let mut coordinators: Vec<FireCoordinator<Aggregator>> = private_keys[..2]
                .iter()
                .map(|private_key| {
                    FireCoordinator::new(Config {
                        public_keys: public_keys.clone(),
                        verify_packet_sigs: false,
                        ..Config::new(num_signers, num_keys, threshold, *private_key)
                    })
                })
                .collect();

            // DKG, with everything delivered to everyone in the same order
            let mut pending = vec![coordinators[0].start_dkg_round(None).unwrap()];
            let mut key = None;
            while !pending.is_empty() {
                let (outbound, results) =
                    feedback_messages(&mut coordinators, &mut signers, &pending);
                if let [OperationResult::Dkg(point)] = results.as_slice() {
                    key = Some(*point);
                }
                pending = outbound;
            }
            let key = key.expect("DKG completes");

            // coordinator 0 leads a signing round, and coordinator 1 follows it
            let msg = b"message";
            let request = coordinators[0]
                .start_signing_round(msg, SignatureType::Frost, None)
                .unwrap();
            coordinators[1].process(&request).unwrap();
            let mut nonces = HashMap::new();
            for signer in signers.iter_mut() {
                let mut replies = signer
                    .process_inbound_messages(std::slice::from_ref(&request), &mut rng)
                    .unwrap();
                nonces.insert(signer.signer_id, replies.remove(0));
            }
            let mut share_request = None;
            for signer_id in leader_order {
                let (packet, _) = coordinators[0].process(&nonces[&signer_id]).unwrap();
                share_request = share_request.or(packet);
            }
            for signer_id in follower_order {
                coordinators[1].process(&nonces[&signer_id]).unwrap();
            }
            let share_request = share_request.expect("the leader has enough nonces");
            let signing_set = |coordinator: &FireCoordinator<Aggregator>| -> Vec<u32> {
                let nonces = &coordinator.message_nonces[&coordinator.message];
                nonces.public_nonces.keys().copied().collect()
            };
            assert_ne!(signing_set(&coordinators[0]), signing_set(&coordinators[1]));

            // the signers answer the leader's request
            let mut shares = vec![];
            for signer in signers.iter_mut() {
                shares.extend(
                    signer
                        .process_inbound_messages(std::slice::from_ref(&share_request), &mut rng)
                        .unwrap(),
                );
            }
            let mut results = [vec![], vec![]];
            for (coordinator, results) in coordinators.iter_mut().zip(results.iter_mut()) {
                for share in &shares {
                    results.extend(coordinator.process(share).unwrap().1);
                }
            }

            // the leader signs
            let [OperationResult::Sign(signature)] = results[0].as_slice() else {
                panic!("expected a signature from the leader, got {:?}", results[0]);
            };
            assert!(signature.verify(&key, msg));
            // the follower does not, and has marked no signer for a share
            assert!(
                matches!(
                    results[1].as_slice(),
                    [] | [OperationResult::SignError(SignError::Coordinator(
                        Error::Aggregator(AggregatorError::BadPartySigs(_))
                    ))]
                ),
                "{:?}",
                results[1]
            );
            assert_marked(
                &coordinators,
                &[],
                "leader and follower with different sets",
            );
        }
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn follower_with_another_signing_set_marks_nobody_for_shares_v1() {
        follower_with_another_signing_set_marks_nobody_for_shares::<v1::Aggregator, v1::Signer>();
    }

    #[test]
    fn follower_with_another_signing_set_marks_nobody_for_shares_v2() {
        follower_with_another_signing_set_marks_nobody_for_shares::<v2::Aggregator, v2::Signer>();
    }
}
