use core::num::TryFromIntError;
use hashbrown::{HashMap, HashSet};
use rand_core::{CryptoRng, RngCore};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
};
use tracing::{debug, error, info, trace, warn};

use crate::{
    common::{
        check_party_public_shares, validate_key_id, validate_signer_id, PolyCommitment,
        PublicNonce, TupleProof,
    },
    curve::{
        ecdsa,
        point::{Error as PointError, Point, G},
        scalar::Scalar,
    },
    errors::{DkgError, EncryptionError, LoadError, SigningError},
    net::{
        dkg_private_shares_digest, dkg_public_shares_digest, BadPrivateShare, DkgBegin, DkgEnd,
        DkgEndBegin, DkgFailure, DkgPrivateBegin, DkgPrivateShares, DkgPrivateSharesDone,
        DkgPrivateSharesDoneAck, DkgPublicShares, DkgPublicSharesDone, DkgPublicSharesDoneAck,
        DkgStatus, Message, NonceRequest, NonceResponse, Packet, SignatureShareRequest,
        SignatureShareResponse, SignatureType, WIRE_VERSION,
    },
    state_machine::{PublicKeys, SignRound, StateMachine},
    traits::{Signer as SignerTrait, SignerState as SignerSavedState},
    util::{decrypt, encrypt, make_shared_secret},
};

#[cfg(any(test, feature = "testing"))]
use crate::net::Signable;

#[derive(Debug, Clone, PartialEq)]
/// Signer states
pub enum State {
    /// The signer is idle
    Idle,
    /// The signer is distributing DKG public shares
    DkgPublicDistribute,
    /// The signer is gathering DKG public shares
    DkgPublicGather,
    /// The signer has acknowledged DkgPublicSharesDone and is waiting for DkgPrivateBegin
    DkgPublicSharesDoneAck,
    /// The signer is distributing DKG private shares
    DkgPrivateDistribute,
    /// The signer is gathering DKG private shares
    DkgPrivateGather,
    /// The signer has acknowledged DkgPrivateSharesDone and is waiting for DkgEndBegin
    DkgPrivateSharesDoneAck,
    /// The signer has sent a nonce and is waiting for a signature share request
    SignGather,
}

impl State {
    /// Whether this is one of the states of a DKG round
    pub fn is_dkg(&self) -> bool {
        !matches!(self, State::Idle | State::SignGather)
    }
}

#[derive(thiserror::Error, Clone, Debug)]
/// Config errors for a signer
#[non_exhaustive]
pub enum ConfigError {
    /// Insufficient keys for the number of signers
    #[error("Insufficient keys for the number of signers")]
    InsufficientKeys,
    /// The threshold was invalid
    #[error("InvalidThreshold")]
    InvalidThreshold,
    /// The signer ID was invalid
    #[error("Invalid signer ID {0}")]
    InvalidSignerId(u32),
    /// The key ID was invalid
    #[error("Invalid key ID {0}")]
    InvalidKeyId(u32),
}

#[derive(thiserror::Error, Clone, Debug)]
/// The error type for a signer
#[non_exhaustive]
pub enum Error {
    /// Config error
    #[error("Config error {0}")]
    Config(#[from] ConfigError),
    /// A nonce response was invalid
    #[error("InvalidNonceResponse")]
    InvalidNonceResponse,
    /// The signature shares of a signing round could not be made
    #[error("Signing error: {0}")]
    Signing(#[from] SigningError),
    /// A bad state change was made
    #[error("Bad State Change: {0}")]
    BadStateChange(String),
    /// An encryption error occurred
    #[error("Encryption error: {0}")]
    Encryption(#[from] EncryptionError),
    #[error("integer conversion error")]
    /// An error during integer conversion operations
    TryFromInt(#[from] TryFromIntError),
    #[error("Missing coordinator public key")]
    /// Missing coordinator public key
    MissingCoordinatorPublicKey,
    #[error("A packet had an invalid signature")]
    /// A packet had an invalid signature
    InvalidPacketSignature,
    #[error("A packet had version {received}, expected {expected}")]
    /// A packet was made by a node with another [`crate::net::WIRE_VERSION`].  This is checked
    /// before the signature, so it proves nothing about the sender.
    PacketVersion {
        /// The version in the packet, `0` if it had none
        received: u32,
        /// The version of this node
        expected: u32,
    },
    #[error("A curve point error {0}")]
    /// A curve point error
    Point(#[from] PointError),
    #[error("missing kex public key for key_id {0}")]
    /// Missing KEX public key for a key_id
    MissingKexPublicKey(u32),
    #[error("the signer holds a key but its key_dkg_id is not set")]
    /// `Signer::signer` holds a key and `Signer::key_dkg_id` is `None`, so a DKG round would
    /// destroy that key.  Set `key_dkg_id` to the id of the DKG round that made it.
    MissingKeyDkgId,
    #[error("bad signer in the saved state: {0}")]
    /// The saved state holds a signer that can't be loaded
    Load(#[from] LoadError),
}

/// The saved state required to reconstruct a signer
///
/// # Restoring a saved state can reuse a nonce
///
/// The state includes the signer's current private nonce, inside `signer`, and another inside the
/// previous key if the signer holds two.  A nonce must go into one signature share and no more:
/// shares made with the same nonce for different signing requests can reveal the signer's key
/// shares.
///
/// A running [`Signer`] makes a nonce for each `NonceRequest`, signs with it once, and replaces it.
/// A saved state does not change.  If it was saved while the signer was in [`State::SignGather`],
/// that is after a `NonceResponse` and before the signature share that uses its nonce, then every
/// signer loaded from it will sign one `SignatureShareRequest` with that same nonce.  That is a
/// reuse if the state is loaded more than once, or if the signer it was saved from went on to sign.
///
/// An application that restores signers must therefore save the state after every message the
/// signer processes and before it sends the replies, and must never run two signers from one saved
/// state.  If it cannot guarantee that for a state in [`State::SignGather`], it can set `state` to
/// [`State::Idle`] before loading it.  The loaded signer then ignores the signature share request
/// of the round in progress and makes a new nonce at the next `NonceRequest`.
///
/// # A state saved during a DKG round holds that round's secrets
///
/// While a signer is in a DKG round, its state holds its private polynomials, the private shares
/// it has received and decrypted, and the key exchange key of the round.  The signer drops all of
/// them when it leaves the round, whether the round completed, failed or was abandoned.  So a
/// state saved when the signer is in no round holds none of them, and a state saved during a
/// round should be replaced by a later one and not kept.
#[derive(Clone)]
pub struct SavedState {
    /// current DKG round ID
    pub dkg_id: u64,
    /// the threshold of the keys needed for a valid signature
    pub threshold: u32,
    /// the threshold of the keys needed for a valid DKG
    pub dkg_threshold: u32,
    /// the total number of signers
    pub total_signers: u32,
    /// the total number of keys
    pub total_keys: u32,
    /// the Signer object
    pub signer: SignerSavedState,
    /// the Signer ID
    pub signer_id: u32,
    /// the current state
    pub state: State,
    /// map of polynomial commitments for each party
    /// party_id => PolyCommitment
    pub commitments: HashMap<u32, PolyCommitment>,
    /// map of decrypted DKG private shares
    /// src_party_id => (dst_key_id => private_share)
    decrypted_shares: HashMap<u32, HashMap<u32, Scalar>>,
    /// shared secrets used to decrypt private shares
    /// src_party_id => (signer_id, dh shared key)
    decryption_keys: HashMap<u32, (u32, Point)>,
    /// invalid private shares
    /// signer_id => {shared_key, tuple_proof}
    pub invalid_private_shares: HashMap<u32, BadPrivateShare>,
    /// public nonces for this signing round
    pub public_nonces: Vec<PublicNonce>,
    /// the private key used to sign messages sent over the network
    network_private_key: Scalar,
    /// the public keys for all signers and coordinator
    pub public_keys: PublicKeys,
    /// the DKG public shares received in this round
    pub dkg_public_shares: BTreeMap<u32, DkgPublicShares>,
    /// the DKG private shares received in this round
    pub dkg_private_shares: BTreeMap<u32, DkgPrivateShares>,
    /// the DKG private begin message received in this round
    pub dkg_private_begin_msg: Option<DkgPrivateBegin>,
    /// the DKG end begin message received in this round
    pub dkg_end_begin_msg: Option<DkgEndBegin>,
    /// pending DkgPublicSharesDone waiting for all public shares to arrive
    pending_public_shares_done: Option<DkgPublicSharesDone>,
    /// pending DkgPrivateSharesDone waiting for all private shares to arrive
    pending_private_shares_done: Option<DkgPrivateSharesDone>,
    /// whether to verify the signature on Packets
    pub verify_packet_sigs: bool,
    /// coordinator public key
    pub coordinator_public_key: Option<ecdsa::PublicKey>,
    /// Ephemeral private key for key exchange
    kex_private_key: Scalar,
    /// Ephemeral public keys for key exchange indexed by key_id
    kex_public_keys: HashMap<u32, Point>,
    /// id of the DKG round that produced the key in `signer`, if it holds one
    key_dkg_id: Option<u64>,
    /// the last signing round answered under the key in `signer`, if any
    last_sign_round: Option<SignRound>,
    /// the key held before the one in `signer`, kept until the coordinator is known to hold the
    /// newer one
    previous_key: Option<PreviousKey<SignerSavedState>>,
    /// the key, by the id of its DKG round, and the signing round that the current nonces were
    /// sent for, until they are used
    nonce_round: Option<(u64, SignRound)>,
}

/// The key a signer held before its newest one
#[derive(Clone, Debug, PartialEq)]
pub struct PreviousKey<S> {
    /// id of the DKG round that produced the key
    pub dkg_id: u64,
    /// the `Signer` object holding the key
    pub signer: S,
    /// The last signing round answered under this key, if any.  See `Signer::last_sign_round`.
    pub last_sign_round: Option<SignRound>,
}

impl fmt::Debug for SavedState {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SavedState")
            .field("dkg_id", &self.dkg_id)
            .field("threshold", &self.threshold)
            .field("dkg_threshold", &self.dkg_threshold)
            .field("total_signers", &self.total_signers)
            .field("total_keys", &self.total_keys)
            .field("signer", &self.signer)
            .field("signer_id", &self.signer_id)
            .field("state", &self.state)
            .field("commitments", &self.commitments)
            .field("invalid_private_shares", &self.invalid_private_shares)
            .field("public_nonces", &self.public_nonces)
            .field("public_keys", &self.public_keys)
            .field("dkg_public_shares", &self.dkg_public_shares)
            .field("dkg_private_begin_msg", &self.dkg_private_begin_msg)
            .field("dkg_end_begin_msg", &self.dkg_end_begin_msg)
            .field("key_dkg_id", &self.key_dkg_id)
            .field("last_sign_round", &self.last_sign_round)
            .finish_non_exhaustive()
    }
}

/// A state machine for a signing round
#[derive(Clone, PartialEq)]
pub struct Signer<SignerType: SignerTrait> {
    /// current DKG round ID
    pub dkg_id: u64,
    /// the threshold of the keys needed for a valid signature
    pub threshold: u32,
    /// the threshold of the keys needed for a valid DKG
    pub dkg_threshold: u32,
    /// the total number of signers
    pub total_signers: u32,
    /// the total number of keys
    pub total_keys: u32,
    /// the Signer object
    pub signer: SignerType,
    /// the Signer ID
    pub signer_id: u32,
    /// the current state
    pub state: State,
    /// map of polynomial commitments for each party
    /// party_id => PolyCommitment
    pub commitments: HashMap<u32, PolyCommitment>,
    /// map of decrypted DKG private shares
    /// src_party_id => (dst_key_id => private_share)
    pub decrypted_shares: HashMap<u32, HashMap<u32, Scalar>>,
    /// shared secrets used to decrypt private shares
    /// src_party_id => (signer_id, dh shared key)
    pub decryption_keys: HashMap<u32, (u32, Point)>,
    /// invalid private shares
    /// signer_id => {shared_key, tuple_proof}
    pub invalid_private_shares: HashMap<u32, BadPrivateShare>,
    /// public nonces for this signing round
    pub public_nonces: Vec<PublicNonce>,
    /// the private key used to sign messages sent over the network
    pub network_private_key: Scalar,
    /// the public keys for all signers and coordinator
    pub public_keys: PublicKeys,
    /// the DKG public shares received in this round
    pub dkg_public_shares: BTreeMap<u32, DkgPublicShares>,
    /// the DKG private shares received in this round
    pub dkg_private_shares: BTreeMap<u32, DkgPrivateShares>,
    /// the DKG private begin message received in this round
    pub dkg_private_begin_msg: Option<DkgPrivateBegin>,
    /// the DKG end begin message received in this round
    pub dkg_end_begin_msg: Option<DkgEndBegin>,
    /// pending DkgPublicSharesDone waiting for all public shares to arrive
    pending_public_shares_done: Option<DkgPublicSharesDone>,
    /// pending DkgPrivateSharesDone waiting for all private shares to arrive
    pending_private_shares_done: Option<DkgPrivateSharesDone>,
    /// whether to verify the signature on Packets
    pub verify_packet_sigs: bool,
    /// coordinator public key
    pub coordinator_public_key: Option<ecdsa::PublicKey>,
    /// Ephemeral private key for key exchange
    kex_private_key: Scalar,
    /// Ephemeral public keys for key exchange indexed by key_id
    kex_public_keys: HashMap<u32, Point>,
    /// ID of the DKG round that produced the key in `signer`, if it holds one.
    ///
    /// To give a new signer a key it did not make itself, for example one made before 16.0.0, set
    /// `signer`, this, and `last_sign_round` if it is known.  Without this the signer ignores
    /// signing requests for the key, and refuses to start a DKG round with `MissingKeyDkgId`.
    pub key_dkg_id: Option<u64>,
    /// The last signing round answered under the key in `signer`, or `None` if there was none.  A
    /// `NonceRequest` for this key that is not above it is ignored, because it could be an old one
    /// sent again.
    ///
    /// This does not cover requests that the signer missed, for example while it was offline: they
    /// are above it until the signer answers a later one.  If the signer goes straight into a DKG
    /// round, sending it a missed request drops it from that round, once per missed request.  Its
    /// keys are not affected.  The same goes for a coordinator that missed another one's request.
    ///
    /// A single request with a very high `sign_id` leaves little or nothing above it, and the
    /// signer then ignores every normal request under this key.  An operator can recover by
    /// setting this field to a lower value on the signers, and `current_sign_id` and
    /// `current_sign_iter_id` in the `SavedState` of every coordinator that saw the request.  That
    /// lets every old request above the new value through again, so set it no lower than the last
    /// signing round known to be genuine.
    pub last_sign_round: Option<SignRound>,
    /// The key held before the one in `signer`.
    ///
    /// A signer that completes a DKG round cannot tell whether the coordinator did, so it keeps
    /// the older key until a message shows that the coordinator holds the newer one.  It never
    /// holds more than these two.
    pub previous_key: Option<PreviousKey<SignerType>>,
    /// The key, by the id of its DKG round, and the signing round that the current nonces were
    /// sent for.  They sign for nothing else, and only once: signing clears this.
    nonce_round: Option<(u64, SignRound)>,
}

impl<SignerType: SignerTrait> fmt::Debug for Signer<SignerType> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Signer")
            .field("dkg_id", &self.dkg_id)
            .field("threshold", &self.threshold)
            .field("dkg_threshold", &self.dkg_threshold)
            .field("total_signers", &self.total_signers)
            .field("total_keys", &self.total_keys)
            .field("signer", &self.signer)
            .field("signer_id", &self.signer_id)
            .field("state", &self.state)
            .field("commitments", &self.commitments)
            .field("invalid_private_shares", &self.invalid_private_shares)
            .field("public_nonces", &self.public_nonces)
            .field("public_keys", &self.public_keys)
            .field("dkg_public_shares", &self.dkg_public_shares)
            .field("dkg_private_begin_msg", &self.dkg_private_begin_msg)
            .field("dkg_end_begin_msg", &self.dkg_end_begin_msg)
            .field("key_dkg_id", &self.key_dkg_id)
            .field("last_sign_round", &self.last_sign_round)
            .finish_non_exhaustive()
    }
}

impl<SignerType: SignerTrait> Signer<SignerType> {
    /// create a Signer
    #[allow(clippy::too_many_arguments)]
    pub fn new<R: RngCore + CryptoRng>(
        threshold: u32,
        dkg_threshold: u32,
        total_signers: u32,
        total_keys: u32,
        signer_id: u32,
        key_ids: Vec<u32>,
        network_private_key: Scalar,
        public_keys: PublicKeys,
        rng: &mut R,
    ) -> Result<Self, Error> {
        if total_signers > total_keys {
            return Err(Error::Config(ConfigError::InsufficientKeys));
        }

        if threshold == 0 || threshold > total_keys {
            return Err(Error::Config(ConfigError::InvalidThreshold));
        }

        if dkg_threshold == 0 || dkg_threshold < threshold {
            return Err(Error::Config(ConfigError::InvalidThreshold));
        }

        if !validate_signer_id(signer_id, total_signers) {
            return Err(Error::Config(ConfigError::InvalidSignerId(signer_id)));
        }

        for key_id in &key_ids {
            if !validate_key_id(*key_id, total_keys) {
                return Err(Error::Config(ConfigError::InvalidKeyId(*key_id)));
            }
        }

        public_keys.validate(total_signers, total_keys)?;

        let mut signer = SignerType::new(
            signer_id,
            &key_ids,
            total_signers,
            total_keys,
            threshold,
            rng,
        );

        // immediately generate nonces with good entropy to avoid protocol attacks
        signer.gen_nonces(&network_private_key, rng);

        debug!("new Signer for signer_id {signer_id} with key_ids {key_ids:?}");
        Ok(Self {
            dkg_id: 0,
            threshold,
            dkg_threshold,
            total_signers,
            total_keys,
            signer,
            signer_id,
            state: State::Idle,
            commitments: Default::default(),
            decrypted_shares: Default::default(),
            decryption_keys: Default::default(),
            invalid_private_shares: Default::default(),
            public_nonces: vec![],
            network_private_key,
            public_keys,
            dkg_public_shares: Default::default(),
            dkg_private_shares: Default::default(),
            dkg_private_begin_msg: Default::default(),
            dkg_end_begin_msg: Default::default(),
            pending_public_shares_done: None,
            pending_private_shares_done: None,
            verify_packet_sigs: true,
            coordinator_public_key: None,
            kex_private_key: Scalar::random(rng),
            kex_public_keys: Default::default(),
            key_dkg_id: None,
            last_sign_round: None,
            previous_key: None,
            nonce_round: None,
        })
    }

    /// Load a signer from the previously saved `state`
    ///
    /// The loaded signer holds the nonce it had when the state was saved.  See [`SavedState`] for
    /// when loading a state reuses a nonce, and how to avoid it.
    pub fn load(state: &SavedState) -> Result<Self, Error> {
        let previous_key = match &state.previous_key {
            Some(key) => Some(PreviousKey {
                dkg_id: key.dkg_id,
                signer: SignerType::load(&key.signer)?,
                last_sign_round: key.last_sign_round,
            }),
            None => None,
        };

        Ok(Self {
            dkg_id: state.dkg_id,
            threshold: state.threshold,
            dkg_threshold: state.dkg_threshold,
            total_signers: state.total_signers,
            total_keys: state.total_keys,
            signer: SignerType::load(&state.signer)?,
            signer_id: state.signer_id,
            state: state.state.clone(),
            commitments: state.commitments.clone(),
            decrypted_shares: state.decrypted_shares.clone(),
            decryption_keys: state.decryption_keys.clone(),
            invalid_private_shares: state.invalid_private_shares.clone(),
            public_nonces: state.public_nonces.clone(),
            network_private_key: state.network_private_key,
            public_keys: state.public_keys.clone(),
            dkg_public_shares: state.dkg_public_shares.clone(),
            dkg_private_shares: state.dkg_private_shares.clone(),
            dkg_private_begin_msg: state.dkg_private_begin_msg.clone(),
            dkg_end_begin_msg: state.dkg_end_begin_msg.clone(),
            pending_public_shares_done: state.pending_public_shares_done.clone(),
            pending_private_shares_done: state.pending_private_shares_done.clone(),
            verify_packet_sigs: state.verify_packet_sigs,
            coordinator_public_key: state.coordinator_public_key,
            kex_private_key: state.kex_private_key,
            kex_public_keys: state.kex_public_keys.clone(),
            key_dkg_id: state.key_dkg_id,
            last_sign_round: state.last_sign_round,
            previous_key,
            nonce_round: state.nonce_round,
        })
    }

    /// Save the state required to reconstruct the signer
    ///
    /// The state includes the signer's current private nonce.  See [`SavedState`] before restoring
    /// a signer from a state that is not the latest one saved.
    pub fn save(&self) -> SavedState {
        SavedState {
            dkg_id: self.dkg_id,
            threshold: self.threshold,
            dkg_threshold: self.dkg_threshold,
            total_signers: self.total_signers,
            total_keys: self.total_keys,
            signer: self.signer.save(),
            signer_id: self.signer_id,
            state: self.state.clone(),
            commitments: self.commitments.clone(),
            decrypted_shares: self.decrypted_shares.clone(),
            decryption_keys: self.decryption_keys.clone(),
            invalid_private_shares: self.invalid_private_shares.clone(),
            public_nonces: self.public_nonces.clone(),
            network_private_key: self.network_private_key,
            public_keys: self.public_keys.clone(),
            dkg_public_shares: self.dkg_public_shares.clone(),
            dkg_private_shares: self.dkg_private_shares.clone(),
            dkg_private_begin_msg: self.dkg_private_begin_msg.clone(),
            dkg_end_begin_msg: self.dkg_end_begin_msg.clone(),
            pending_public_shares_done: self.pending_public_shares_done.clone(),
            pending_private_shares_done: self.pending_private_shares_done.clone(),
            verify_packet_sigs: self.verify_packet_sigs,
            coordinator_public_key: self.coordinator_public_key,
            kex_private_key: self.kex_private_key,
            kex_public_keys: self.kex_public_keys.clone(),
            key_dkg_id: self.key_dkg_id,
            last_sign_round: self.last_sign_round,
            previous_key: self.previous_key.as_ref().map(|key| PreviousKey {
                dkg_id: key.dkg_id,
                signer: key.signer.save(),
                last_sign_round: key.last_sign_round,
            }),
            nonce_round: self.nonce_round,
        }
    }

    /// Reset internal state for DKG round `dkg_id`: round and signing state are cleared, new
    /// polynomials are made for the round, and the held key, if any, is kept
    pub fn reset<T: RngCore + CryptoRng>(&mut self, dkg_id: u64, rng: &mut T) {
        self.dkg_id = dkg_id;
        self.clear_dkg_round(rng);
        self.signer.reset_polys(rng);
        self.public_nonces.clear();
        self.nonce_round = None;
        self.state = State::Idle;
    }

    /// Drop everything a DKG round accumulates, its secrets included: the private polynomials,
    /// the private shares received and the keys that decrypted them, and the key exchange key.
    /// The held key is not round state and is untouched.
    ///
    /// It is dropped as soon as the signer leaves a round, whether the round completed, failed or
    /// was abandoned, and not only when the next one begins.  So a signer that is in no DKG round
    /// holds none of it.  The one exception is harmless: a new signer has a polynomial that no
    /// round has used, and the first round replaces it.
    fn clear_dkg_round<T: RngCore + CryptoRng>(&mut self, rng: &mut T) {
        self.commitments.clear();
        self.decrypted_shares.clear();
        self.decryption_keys.clear();
        self.invalid_private_shares.clear();
        self.signer.clear_polys();
        self.dkg_public_shares.clear();
        self.dkg_private_shares.clear();
        self.dkg_private_begin_msg = None;
        self.dkg_end_begin_msg = None;
        self.pending_public_shares_done = None;
        self.pending_private_shares_done = None;
        // there is no empty value for this key, so the round's one is replaced
        self.kex_private_key = Scalar::random(rng);
        self.kex_public_keys.clear();
    }

    /// Leave the DKG round in progress: drop what it accumulated and go back to `Idle`
    fn leave_dkg_round<T: RngCore + CryptoRng>(&mut self, rng: &mut T) -> Result<(), Error> {
        self.clear_dkg_round(rng);
        self.move_to(State::Idle)
    }

    /// What this signer still holds of a DKG round, by name; empty when it holds nothing.  The key
    /// exchange key is not listed, because it is replaced and never empty.
    #[cfg(any(test, feature = "testing"))]
    pub(crate) fn dkg_round_leftovers(&self) -> Vec<&'static str> {
        let has_polynomial = |signer: &SignerType| {
            let parties = signer.save().parties;
            parties.iter().any(|(_, party)| party.polynomial.is_some())
        };
        let previous_has_polynomial = self
            .previous_key
            .as_ref()
            .is_some_and(|key| has_polynomial(&key.signer));
        [
            ("polynomial", has_polynomial(&self.signer)),
            ("previous key's polynomial", previous_has_polynomial),
            ("commitments", !self.commitments.is_empty()),
            ("decrypted_shares", !self.decrypted_shares.is_empty()),
            ("decryption_keys", !self.decryption_keys.is_empty()),
            (
                "invalid_private_shares",
                !self.invalid_private_shares.is_empty(),
            ),
            ("dkg_public_shares", !self.dkg_public_shares.is_empty()),
            ("dkg_private_shares", !self.dkg_private_shares.is_empty()),
            (
                "dkg_private_begin_msg",
                self.dkg_private_begin_msg.is_some(),
            ),
            ("dkg_end_begin_msg", self.dkg_end_begin_msg.is_some()),
            (
                "pending_public_shares_done",
                self.pending_public_shares_done.is_some(),
            ),
            (
                "pending_private_shares_done",
                self.pending_private_shares_done.is_some(),
            ),
            ("kex_public_keys", !self.kex_public_keys.is_empty()),
        ]
        .into_iter()
        .filter(|(_, held)| *held)
        .map(|(name, _)| name)
        .collect()
    }

    /// The ids of the DKG rounds that produced the keys this signer holds, newest first
    pub fn held_key_dkg_ids(&self) -> Vec<u64> {
        let previous = self.previous_key.as_ref().map(|key| key.dkg_id);
        self.key_dkg_id.into_iter().chain(previous).collect()
    }

    /// Whether no nonce is held with both keys
    #[cfg(any(test, feature = "testing"))]
    pub(crate) fn keys_have_distinct_nonces(&self) -> bool {
        let Some(previous) = &self.previous_key else {
            return true;
        };
        let nonces = |signer: &SignerType| -> Vec<_> {
            let state = signer.save();
            state.parties.into_iter().map(|(_, p)| p.nonce).collect()
        };
        let previous = nonces(&previous.signer);
        nonces(&self.signer).iter().all(|n| !previous.contains(n))
    }

    /// The `Signer` holding the key produced by DKG round `dkg_id`, and the last signing round
    /// answered under that key, if this signer has it
    fn held_key(&mut self, dkg_id: u64) -> Option<(&mut SignerType, &mut Option<SignRound>)> {
        if self.key_dkg_id == Some(dkg_id) {
            return Some((&mut self.signer, &mut self.last_sign_round));
        }
        self.previous_key
            .as_mut()
            .filter(|key| key.dkg_id == dkg_id)
            .map(|key| (&mut key.signer, &mut key.last_sign_round))
    }

    /// Record that `signer`, which held `self.key_dkg_id` until now, has the key of the DKG round
    /// that just completed.  `old` is `signer` as it was before.
    ///
    /// With two keys already held it is the older that stays: the coordinator had not named the
    /// other when this round started, so nothing shows it was ever installed.
    fn install_key<R: RngCore + CryptoRng>(&mut self, mut old: SignerType, rng: &mut R) {
        let old_dkg_id = self.key_dkg_id.replace(self.dkg_id);
        // nothing has been signed under the new key
        let last_sign_round = self.last_sign_round.take();
        if let (Some(dkg_id), None) = (old_dkg_id, &self.previous_key) {
            old.clear_polys();
            // `old` is a copy, and a nonce must never sign under two keys
            old.gen_nonces(&self.network_private_key, rng);
            self.previous_key = Some(PreviousKey {
                dkg_id,
                signer: old,
                last_sign_round,
            });
        }
    }

    /// The coordinator started a DKG round holding the key of round `held`: keep that key only.
    /// If this signer doesn't have it, or the coordinator holds none, nothing is dropped.
    fn keep_coordinators_key(&mut self, held: Option<u64>) {
        let Some(held) = held else { return };
        if self.key_dkg_id == Some(held) {
            self.previous_key = None;
        } else if let Some(key) = self.previous_key.take_if(|key| key.dkg_id == held) {
            info!(
                signer_id = %self.signer_id,
                dropped = ?self.key_dkg_id,
                kept = %key.dkg_id,
                "Dropping the key of a DKG round the coordinator did not complete"
            );
            self.signer = key.signer;
            self.key_dkg_id = Some(key.dkg_id);
            self.last_sign_round = key.last_sign_round;
        } else {
            warn!(
                signer_id = %self.signer_id,
                %held,
                held_here = ?self.held_key_dkg_ids(),
                "The coordinator holds a key this signer does not have"
            );
        }
    }

    /// Process the slice of packets
    ///
    /// For tests.  It stops at the first error and drops the replies already made.
    #[cfg(any(test, feature = "testing"))]
    pub fn process_inbound_messages<R: RngCore + CryptoRng>(
        &mut self,
        packets: &[Packet],
        rng: &mut R,
    ) -> Result<Vec<Packet>, Error> {
        let mut responses = vec![];
        for packet in packets {
            let outbounds = self.process(packet, rng)?;
            // In every test that goes through here: a signer that is in no DKG round holds
            // nothing of one
            #[cfg(test)]
            if !self.state.is_dkg() {
                let mut leftovers = self.dkg_round_leftovers();
                if self.dkg_id == 0 {
                    // it has begun no round yet, and still has the polynomial it was made with
                    leftovers.retain(|name| *name != "polynomial");
                }
                assert!(
                    leftovers.is_empty(),
                    "signer {} is {:?} and still holds {leftovers:?}",
                    self.signer_id,
                    self.state
                );
            }
            for out in outbounds {
                let msg = Packet {
                    version: WIRE_VERSION,
                    sig: out
                        .sign(&self.network_private_key)
                        .expect("Failed to sign message"),
                    msg: out,
                };
                responses.push(msg);
            }
        }
        Ok(responses)
    }

    /// process the passed incoming message, and return any outgoing messages needed in response
    ///
    /// The answer to a `NonceRequest` is made only once.  If it is lost, sending the same request
    /// again gets no other: the coordinator must use a new `sign_iter_id` or `sign_id`.
    pub fn process<R: RngCore + CryptoRng>(
        &mut self,
        packet: &Packet,
        rng: &mut R,
    ) -> Result<Vec<Message>, Error> {
        if packet.version != WIRE_VERSION {
            return Err(Error::PacketVersion {
                received: packet.version,
                expected: WIRE_VERSION,
            });
        }
        if self.verify_packet_sigs {
            let Some(coordinator_public_key) = self.coordinator_public_key else {
                return Err(Error::MissingCoordinatorPublicKey);
            };
            if !packet.verify(&self.public_keys, &coordinator_public_key) {
                return Err(Error::InvalidPacketSignature);
            }
        }
        let out_msgs = match (&self.state, &packet.msg) {
            // DkgBegin restarts DKG from any state
            (_, Message::DkgBegin(msg)) => self.dkg_begin(msg, rng),
            // DKG public phase
            (State::DkgPublicGather, Message::DkgPublicShares(msg)) => self.dkg_public_share(msg),
            (State::DkgPublicGather, Message::DkgPublicSharesDone(msg)) => {
                self.dkg_public_shares_done(msg, rng)
            }
            // DKG private phase
            (State::DkgPublicSharesDoneAck, Message::DkgPrivateBegin(msg)) => {
                self.dkg_private_begin(msg, rng)
            }
            (State::DkgPrivateGather, Message::DkgPrivateShares(msg)) => {
                self.dkg_private_shares(msg, rng)
            }
            (State::DkgPrivateGather, Message::DkgPrivateSharesDone(msg)) => {
                self.dkg_private_shares_done(msg, rng)
            }
            // DKG end phase: by the time we reach DkgPrivateSharesDoneAck we have all
            // public and private shares, so DkgEndBegin directly triggers dkg_ended
            (State::DkgPrivateSharesDoneAck, Message::DkgEndBegin(msg)) => {
                // A `DkgEndBegin` that is not for this round, for example an old one sent again,
                // is ignored like any other message that is not for it: the round goes on
                if !self.accept_dkg_end_begin(msg) {
                    return Ok(vec![]);
                }
                let out = vec![self.dkg_ended(rng)?];
                // The round is over for this signer whatever it reported.  A new key is in
                // `signer` by now, and nothing else of the round is needed again.
                self.leave_dkg_round(rng)?;
                Ok(out)
            }
            // Signing phase: NonceRequest accepted from any state.  From Idle or SignGather
            // (coordinator retry) it just signs; from a DKG state it abandons the round, but only
            // if it is for a key this signer holds.
            (_, Message::NonceRequest(msg)) => self.nonce_request(msg, rng),
            (State::SignGather, Message::SignatureShareRequest(msg)) => {
                self.sign_share_request(msg, rng)
            }
            // Messages signers never process
            (
                _,
                Message::DkgEnd(_)
                | Message::DkgPublicSharesDoneAck(_)
                | Message::DkgPrivateSharesDoneAck(_)
                | Message::NonceResponse(_)
                | Message::SignatureShareResponse(_),
            ) => Ok(vec![]),
            // Unexpected state+message combination
            (state, msg) => {
                warn!(
                    signer_id = %self.signer_id,
                    ?state,
                    msg_type = ?std::mem::discriminant(msg),
                    "unexpected message in state, dropping"
                );
                Ok(vec![])
            }
        };

        out_msgs
    }

    /// DKG is done so compute secrets
    ///
    /// [`Signer::process`] calls this for a `DkgEndBegin`, and then drops everything else the
    /// round accumulated, whatever the outcome.
    pub fn dkg_ended<R: RngCore + CryptoRng>(&mut self, rng: &mut R) -> Result<Message, Error> {
        if !self.can_dkg_end() {
            return Ok(Message::DkgEnd(DkgEnd {
                dkg_id: self.dkg_id,
                signer_id: self.signer_id,
                status: DkgStatus::Failure(DkgFailure::BadState),
            }));
        }

        // only use the public shares from the DkgEndBegin signers
        let mut missing_public_shares = HashSet::new();
        let mut missing_private_shares = HashSet::new();
        let mut bad_public_shares = HashSet::new();
        let threshold: usize = self.threshold.try_into()?;

        let Some(dkg_end_begin) = &self.dkg_end_begin_msg else {
            // no cached DkgEndBegin message
            return Ok(Message::DkgEnd(DkgEnd {
                dkg_id: self.dkg_id,
                signer_id: self.signer_id,
                status: DkgStatus::Failure(DkgFailure::BadState),
            }));
        };

        // Refuse to compute key shares unless the coordinator accepted the same private shares we
        // did.  An honest coordinator aborts before this point on any mismatch, so a mismatch here
        // means the coordinator is faulty or equivocating; report it rather than completing DKG.
        if dkg_end_begin.private_shares_digest != self.private_shares_digest() {
            warn!(
                signer_id = %self.signer_id,
                dkg_id = %self.dkg_id,
                "DkgEndBegin private_shares_digest does not match our accepted private shares, not completing DKG"
            );
            return Ok(Message::DkgEnd(DkgEnd {
                dkg_id: self.dkg_id,
                signer_id: self.signer_id,
                status: DkgStatus::Failure(DkgFailure::PrivateSharesDigestMismatch),
            }));
        }

        // fist check to see if dkg_threshold has been met
        let signer_ids_set: HashSet<u32> = dkg_end_begin
            .signer_ids
            .iter()
            .filter(|&&id| id < self.total_signers)
            .copied()
            .collect::<HashSet<u32>>();
        let mut num_dkg_keys = 0u32;
        for id in &signer_ids_set {
            if let Some(key_ids) = self.public_keys.signer_key_ids.get(id) {
                let len: u32 = key_ids.len().try_into()?;
                num_dkg_keys = num_dkg_keys.saturating_add(len);
            }
        }

        if num_dkg_keys < self.dkg_threshold {
            return Ok(Message::DkgEnd(DkgEnd {
                dkg_id: self.dkg_id,
                signer_id: self.signer_id,
                status: DkgStatus::Failure(DkgFailure::Threshold),
            }));
        }

        // The key is computed over the signers in DkgEndBegin.  If we are not one of them, the
        // coordinator did not accept us into this round, and we take no part in its key: we
        // compute no key shares and do not mark DKG as completed.
        if !signer_ids_set.contains(&self.signer_id) {
            warn!(
                signer_id = %self.signer_id,
                dkg_id = %self.dkg_id,
                "signer_id not in DkgEndBegin, not completing DKG"
            );
            return Ok(Message::DkgEnd(DkgEnd {
                dkg_id: self.dkg_id,
                signer_id: self.signer_id,
                status: DkgStatus::Failure(DkgFailure::BadState),
            }));
        }

        for signer_id in &signer_ids_set {
            if let Some(shares) = self.dkg_public_shares.get(signer_id) {
                if shares.comms.is_empty() {
                    missing_public_shares.insert(*signer_id);
                } else {
                    for (party_id, comm) in shares.comms.iter() {
                        if !check_party_public_shares(
                            *party_id,
                            comm,
                            threshold,
                            &self.dkg_id.to_be_bytes(),
                        ) {
                            bad_public_shares.insert(*signer_id);
                        } else {
                            self.commitments.insert(*party_id, comm.clone());
                        }
                    }
                }
            } else {
                missing_public_shares.insert(*signer_id);
            }
            if let Some(shares) = self.dkg_private_shares.get(signer_id) {
                // signer_id sent shares, but make sure that it sent shares for every one of this signer's key_ids
                if shares.shares.is_empty() {
                    missing_private_shares.insert(*signer_id);
                } else {
                    for dst_key_id in self.signer.get_key_ids() {
                        for (_src_key_id, shares) in &shares.shares {
                            if shares.get(&dst_key_id).is_none() {
                                missing_private_shares.insert(*signer_id);
                            }
                        }
                    }
                }
            } else {
                missing_private_shares.insert(*signer_id);
            }
        }

        if !missing_public_shares.is_empty() {
            return Ok(Message::DkgEnd(DkgEnd {
                dkg_id: self.dkg_id,
                signer_id: self.signer_id,
                status: DkgStatus::Failure(DkgFailure::MissingPublicShares(missing_public_shares)),
            }));
        }

        if !bad_public_shares.is_empty() {
            return Ok(Message::DkgEnd(DkgEnd {
                dkg_id: self.dkg_id,
                signer_id: self.signer_id,
                status: DkgStatus::Failure(DkgFailure::BadPublicShares(bad_public_shares)),
            }));
        }

        if !missing_private_shares.is_empty() {
            return Ok(Message::DkgEnd(DkgEnd {
                dkg_id: self.dkg_id,
                signer_id: self.signer_id,
                status: DkgStatus::Failure(DkgFailure::MissingPrivateShares(
                    missing_private_shares,
                )),
            }));
        }

        // Only the signers in DkgEndBegin take part in this key.  We can hold private shares from
        // a signer the coordinator did not accept, if they reached us before the accepted set did.
        // compute_secrets leaves such shares out of the key because the signer has no commitment
        // in self.commitments, and an undecryptable share from it is not a reason to fail the
        // round: reporting it would accuse a signer the coordinator holds no shares from.
        let invalid_private_shares: HashMap<u32, BadPrivateShare> = self
            .invalid_private_shares
            .iter()
            .filter(|(signer_id, _)| signer_ids_set.contains(*signer_id))
            .map(|(signer_id, bad_share)| (*signer_id, bad_share.clone()))
            .collect();

        let old_signer = self.signer.clone();
        let dkg_end = if invalid_private_shares.is_empty() {
            match self.signer.compute_secrets(
                &self.decrypted_shares,
                &self.commitments,
                &self.dkg_id.to_be_bytes(),
            ) {
                Ok(()) => DkgEnd {
                    dkg_id: self.dkg_id,
                    signer_id: self.signer_id,
                    status: DkgStatus::Success,
                },
                Err(dkg_error_map) => {
                    // we've handled everything except BadPrivateShares and Point both of which should map to DkgFailure::BadPrivateShares
                    let mut bad_private_shares = HashMap::new();
                    for (_my_party_id, dkg_error) in dkg_error_map {
                        if let DkgError::BadPrivateShares(party_ids) = dkg_error {
                            for party_id in party_ids {
                                if let Some((party_signer_id, _shared_key)) =
                                    &self.decryption_keys.get(&party_id)
                                {
                                    bad_private_shares.insert(
                                        *party_signer_id,
                                        self.make_bad_private_share(*party_signer_id, rng)?,
                                    );
                                } else {
                                    warn!("DkgError::BadPrivateShares from party_id {party_id} but no (signer_id, shared_secret) cached");
                                }
                            }
                        } else {
                            warn!("Got unexpected dkg_error {dkg_error:?}");
                        }
                    }
                    DkgEnd {
                        dkg_id: self.dkg_id,
                        signer_id: self.signer_id,
                        status: DkgStatus::Failure(DkgFailure::BadPrivateShares(
                            bad_private_shares,
                        )),
                    }
                }
            }
        } else {
            DkgEnd {
                dkg_id: self.dkg_id,
                signer_id: self.signer_id,
                status: DkgStatus::Failure(DkgFailure::BadPrivateShares(invalid_private_shares)),
            }
        };

        if matches!(dkg_end.status, DkgStatus::Success) {
            self.install_key(old_signer, rng);
        }

        info!(
            signer_id = %self.signer_id,
            dkg_id = %self.dkg_id,
            status = ?dkg_end.status,
            "sending DkgEnd"
        );

        let dkg_end = Message::DkgEnd(dkg_end);
        Ok(dkg_end)
    }

    /// do we have all DkgPublicShares?
    pub fn public_shares_done(&self) -> bool {
        debug!(
            "public_shares_done state {:?} commitments {}",
            self.state,
            self.commitments.len(),
        );
        self.state == State::DkgPublicGather
            && u32::try_from(self.commitments.len()) == Ok(self.signer.get_num_parties())
    }

    /// do we have all DkgPublicShares and DkgPrivateShares?
    pub fn can_dkg_end(&self) -> bool {
        debug!(
            "can_dkg_end: state {:?} DkgPrivateBegin {} DkgEndBegin {}",
            self.state,
            self.dkg_private_begin_msg.is_some(),
            self.dkg_end_begin_msg.is_some(),
        );

        if self.state == State::DkgPrivateGather || self.state == State::DkgPrivateSharesDoneAck {
            if let Some(dkg_private_begin) = &self.dkg_private_begin_msg {
                // need public shares from active signers
                for signer_id in &dkg_private_begin.signer_ids {
                    if !self.dkg_public_shares.contains_key(signer_id) {
                        debug!("can_dkg_end: false, missing public shares from signer {signer_id}");
                        return false;
                    }
                }

                if let Some(dkg_end_begin) = &self.dkg_end_begin_msg {
                    // need private shares from active signers
                    for signer_id in &dkg_end_begin.signer_ids {
                        if !self.dkg_private_shares.contains_key(signer_id) {
                            debug!("can_dkg_end: false, missing private shares from signer {signer_id}");
                            return false;
                        }
                    }
                    debug!("can_dkg_end: true");

                    return true;
                }
            }
        } else {
            debug!("can_dkg_end: false, bad state {:?}", self.state);
            return false;
        }
        false
    }

    fn nonce_request<R: RngCore + CryptoRng>(
        &mut self,
        nonce_request: &NonceRequest,
        rng: &mut R,
    ) -> Result<Vec<Message>, Error> {
        let round = SignRound::from(nonce_request);
        let Some((_, last_sign_round)) = self.held_key(nonce_request.dkg_id) else {
            warn!(
                signer_id = %self.signer_id,
                got = %nonce_request.dkg_id,
                held = ?self.held_key_dkg_ids(),
                "NonceRequest rejected: not for a key this signer holds"
            );
            return Ok(vec![]);
        };
        // Signing rounds under a key only go up: an old or repeated request must not replace the
        // nonces of a signing round in progress, end a DKG round or drop a key.
        if last_sign_round.is_some_and(|last| round <= last) {
            let last = *last_sign_round;
            warn!(
                signer_id = %self.signer_id,
                dkg_id = %nonce_request.dkg_id,
                got = ?round,
                ?last,
                "NonceRequest ignored: not above the last signing round under this key"
            );
            return Ok(vec![]);
        }
        *last_sign_round = Some(round);
        if self.state.is_dkg() {
            warn!(
                signer_id = %self.signer_id,
                dkg_id = %self.dkg_id,
                state = ?self.state,
                "Abandoning the DKG round in progress to sign under the held key"
            );
            self.leave_dkg_round(rng)?;
        }
        // The coordinator holds this key, so an older one is superseded.  A newer one is not
        // dropped here: this could be an old request that this signer had missed.
        if self.key_dkg_id == Some(nonce_request.dkg_id) {
            self.previous_key = None;
        }
        let mut msgs = vec![];
        let signer_id = self.signer_id;
        let network_private_key = self.network_private_key;
        let Some((signer, _)) = self.held_key(nonce_request.dkg_id) else {
            return Ok(vec![]);
        };
        let key_ids = signer.get_key_ids();
        let nonces = signer.gen_nonces(&network_private_key, rng);
        self.nonce_round = Some((nonce_request.dkg_id, round));

        let response = NonceResponse {
            dkg_id: nonce_request.dkg_id,
            sign_id: nonce_request.sign_id,
            sign_iter_id: nonce_request.sign_iter_id,
            signer_id,
            key_ids,
            nonces,
            message: nonce_request.message.clone(),
        };

        let response = Message::NonceResponse(response);

        info!(
            %signer_id,
            dkg_id = %nonce_request.dkg_id,
            sign_id = %nonce_request.sign_id,
            sign_iter_id = %nonce_request.sign_iter_id,
            "sending NonceResponse"
        );
        msgs.push(response);
        self.move_to(State::SignGather)?;

        Ok(msgs)
    }

    fn sign_share_request<R: RngCore + CryptoRng>(
        &mut self,
        sign_request: &SignatureShareRequest,
        rng: &mut R,
    ) -> Result<Vec<Message>, Error> {
        let round = (sign_request.dkg_id, SignRound::from(sign_request));
        if self.nonce_round != Some(round) {
            warn!(
                signer_id = %self.signer_id,
                got = ?round,
                expected = ?self.nonce_round,
                "SignatureShareRequest rejected: the current nonces were not sent for this key and signing round"
            );
            return Ok(vec![]);
        }
        let signer_id_set = sign_request
            .nonce_responses
            .iter()
            .map(|nr| nr.signer_id)
            .collect::<BTreeSet<u32>>();

        // The expected usage is that Signer IDs start at zero and
        // increment by one until self.total_signers - 1. So the checks
        // here should be sufficient for catching empty signer ID sets,
        // duplicate signer IDs, or unknown signer IDs.
        let is_invalid_request = sign_request.nonce_responses.len() != signer_id_set.len()
            || signer_id_set.is_empty()
            || signer_id_set.last() >= Some(&self.total_signers);

        if is_invalid_request {
            warn!("received an invalid SignatureShareRequest");
            return Err(Error::InvalidNonceResponse);
        }

        let nonces = sign_request
            .nonce_responses
            .iter()
            .flat_map(|nr| nr.nonces.clone())
            .collect::<Vec<PublicNonce>>();

        for nonce in &nonces {
            if !nonce.is_valid() {
                warn!(
                    signer_id = %self.signer_id,
                    "received an SignatureShareRequest with invalid nonce"
                );
                return Err(Error::InvalidNonceResponse);
            }
        }

        // The key set this signer interpolates over must come from the public key assignment, not
        // from the request: the nested NonceResponses are relayed by the coordinator.  So every
        // NonceResponse must carry exactly the configured key IDs of its signer.  The request's
        // order is kept rather than re-derived, because v1 pairs key IDs with nonces by position.
        for nonce_response in &sign_request.nonce_responses {
            let Some(configured) = self
                .public_keys
                .signer_key_ids
                .get(&nonce_response.signer_id)
            else {
                warn!(
                    signer_id = %self.signer_id,
                    nonce_signer_id = %nonce_response.signer_id,
                    "SignatureShareRequest carries a NonceResponse from a signer with no configured key_ids"
                );
                return Err(Error::InvalidNonceResponse);
            };
            let claimed: HashSet<u32> = nonce_response.key_ids.iter().copied().collect();
            if claimed.len() != nonce_response.key_ids.len() || &claimed != configured {
                warn!(
                    signer_id = %self.signer_id,
                    nonce_signer_id = %nonce_response.signer_id,
                    "SignatureShareRequest carries a NonceResponse whose key_ids differ from that signer's configured key_ids"
                );
                return Err(Error::InvalidNonceResponse);
            }
            // Nonces are paired with parties by position over the whole request, so one signer
            // with too many or too few would shift those of the signers after it
            let expected =
                SignerType::nonce_party_ids(nonce_response.signer_id, &nonce_response.key_ids)
                    .len();
            if nonce_response.nonces.len() != expected {
                warn!(
                    signer_id = %self.signer_id,
                    nonce_signer_id = %nonce_response.signer_id,
                    %expected,
                    got = %nonce_response.nonces.len(),
                    "SignatureShareRequest carries a NonceResponse with the wrong number of nonces"
                );
                return Err(Error::InvalidNonceResponse);
            }
        }

        debug!(signer_id = %self.signer_id, "received a valid SignatureShareRequest");

        if signer_id_set.contains(&self.signer_id) {
            let key_ids: Vec<u32> = sign_request
                .nonce_responses
                .iter()
                .flat_map(|nr| nr.key_ids.iter().copied())
                .collect::<Vec<u32>>();

            let signer_ids = signer_id_set.into_iter().collect::<Vec<_>>();
            let msg = &sign_request.message;
            let network_private_key = self.network_private_key;
            let Some((signer, _)) = self.held_key(sign_request.dkg_id) else {
                return Ok(vec![]);
            };
            let signature_shares = match sign_request.signature_type {
                SignatureType::Taproot(merkle_root) => {
                    signer.sign_taproot(msg, &signer_ids, &key_ids, &nonces, merkle_root)?
                }
                SignatureType::Schnorr => {
                    signer.sign_schnorr(msg, &signer_ids, &key_ids, &nonces)?
                }
                SignatureType::Frost => signer.sign(msg, &signer_ids, &key_ids, &nonces)?,
            };

            signer.gen_nonces(&network_private_key, rng);
            self.nonce_round = None;

            let response = SignatureShareResponse {
                dkg_id: sign_request.dkg_id,
                sign_id: sign_request.sign_id,
                sign_iter_id: sign_request.sign_iter_id,
                signer_id: self.signer_id,
                signature_shares,
            };
            info!(
                signer_id = %self.signer_id,
                dkg_id = %sign_request.dkg_id,
                sign_id = %sign_request.sign_id,
                sign_iter_id = %sign_request.sign_iter_id,
                "sending SignatureShareResponse"
            );

            self.move_to(State::Idle)?;
            Ok(vec![Message::SignatureShareResponse(response)])
        } else {
            debug!(signer_id = %self.signer_id, "signer not included in SignatureShareRequest");
            self.nonce_round = None;
            self.move_to(State::Idle)?;
            Ok(Vec::new())
        }
    }

    fn dkg_begin<R: RngCore + CryptoRng>(
        &mut self,
        dkg_begin: &DkgBegin,
        rng: &mut R,
    ) -> Result<Vec<Message>, Error> {
        // Round ids only go up: an old or repeated DkgBegin, e.g. a replay, must not reset a round
        // in progress
        let highest = self
            .key_dkg_id
            .map_or(self.dkg_id, |key_dkg_id| self.dkg_id.max(key_dkg_id));
        if dkg_begin.dkg_id <= highest {
            warn!(
                signer_id = %self.signer_id,
                got = %dkg_begin.dkg_id,
                %highest,
                "DkgBegin ignored: dkg_id not above the current round and key"
            );
            return Ok(vec![]);
        }
        // A key with no round id was put here by hand.  This round would replace it as if there
        // were none, and it could not be recovered.
        if self.key_dkg_id.is_none() && self.signer.save().group_key != Point::default() {
            return Err(Error::MissingKeyDkgId);
        }
        self.keep_coordinators_key(dkg_begin.key_dkg_id);
        self.reset(dkg_begin.dkg_id, rng);
        self.move_to(State::DkgPublicDistribute)?;

        self.dkg_public_begin(rng)
    }

    /// Digest of the public shares this signer has accepted for the current DKG round
    fn public_shares_digest(&self) -> [u8; 32] {
        dkg_public_shares_digest(self.dkg_id, &self.dkg_public_shares)
    }

    /// Digest of the private shares this signer has accepted for the current DKG round
    fn private_shares_digest(&self) -> [u8; 32] {
        dkg_private_shares_digest(self.dkg_id, &self.dkg_private_shares)
    }

    fn dkg_public_shares_done<R: RngCore + CryptoRng>(
        &mut self,
        msg: &DkgPublicSharesDone,
        rng: &mut R,
    ) -> Result<Vec<Message>, Error> {
        if msg.dkg_id != self.dkg_id {
            warn!(
                signer_id = %self.signer_id,
                got = %msg.dkg_id,
                expected = %self.dkg_id,
                "DkgPublicSharesDone dkg_id mismatch"
            );
            return Ok(vec![]);
        }
        // Reject any unknown signer IDs
        let unknown_ids: Vec<u32> = msg
            .signer_ids
            .iter()
            .filter(|id| !self.public_keys.signers.contains_key(*id))
            .copied()
            .collect();
        if !unknown_ids.is_empty() {
            warn!(
                signer_id = %self.signer_id,
                ?unknown_ids,
                "DkgPublicSharesDone contains unknown signer_ids"
            );
            return Ok(vec![]);
        }
        if !msg.signer_ids.contains(&self.signer_id) {
            warn!(
                signer_id = %self.signer_id,
                "signer_id not in DkgPublicSharesDone, coordinator did not receive our public shares"
            );
            self.leave_dkg_round(rng)?;
            return Ok(vec![]);
        }
        // Discard any shares already collected from signers not in the coordinator's accepted list
        self.dkg_public_shares
            .retain(|id, _| msg.signer_ids.contains(id));

        let have_all = msg
            .signer_ids
            .iter()
            .all(|id| self.dkg_public_shares.contains_key(id));
        if have_all {
            let ack = DkgPublicSharesDoneAck {
                dkg_id: self.dkg_id,
                signer_id: self.signer_id,
                public_shares_digest: self.public_shares_digest(),
            };
            self.move_to(State::DkgPublicSharesDoneAck)?;
            Ok(vec![Message::DkgPublicSharesDoneAck(ack)])
        } else {
            debug!(
                signer_id = %self.signer_id,
                "DkgPublicSharesDone received but missing some public shares, waiting"
            );
            self.pending_public_shares_done = Some(msg.clone());
            Ok(vec![])
        }
    }

    fn dkg_private_shares_done<R: RngCore + CryptoRng>(
        &mut self,
        msg: &DkgPrivateSharesDone,
        rng: &mut R,
    ) -> Result<Vec<Message>, Error> {
        if msg.dkg_id != self.dkg_id {
            warn!(
                signer_id = %self.signer_id,
                got = %msg.dkg_id,
                expected = %self.dkg_id,
                "DkgPrivateSharesDone dkg_id mismatch"
            );
            return Ok(vec![]);
        }
        // Reject any unknown signer IDs
        let unknown_ids: Vec<u32> = msg
            .signer_ids
            .iter()
            .filter(|id| !self.public_keys.signers.contains_key(*id))
            .copied()
            .collect();
        if !unknown_ids.is_empty() {
            warn!(
                signer_id = %self.signer_id,
                ?unknown_ids,
                "DkgPrivateSharesDone contains unknown signer_ids"
            );
            return Ok(vec![]);
        }
        if !msg.signer_ids.contains(&self.signer_id) {
            warn!(
                signer_id = %self.signer_id,
                "signer_id not in DkgPrivateSharesDone, coordinator did not receive our private shares"
            );
            self.leave_dkg_round(rng)?;
            return Ok(vec![]);
        }
        // Discard any shares already collected from signers not in the coordinator's accepted list
        self.dkg_private_shares
            .retain(|id, _| msg.signer_ids.contains(id));

        let have_all = msg
            .signer_ids
            .iter()
            .all(|id| self.dkg_private_shares.contains_key(id));
        if have_all {
            let ack = DkgPrivateSharesDoneAck {
                dkg_id: self.dkg_id,
                signer_id: self.signer_id,
                private_shares_digest: self.private_shares_digest(),
            };
            self.move_to(State::DkgPrivateSharesDoneAck)?;
            Ok(vec![Message::DkgPrivateSharesDoneAck(ack)])
        } else {
            debug!(
                signer_id = %self.signer_id,
                "DkgPrivateSharesDone received but missing some private shares, waiting"
            );
            self.pending_private_shares_done = Some(msg.clone());
            Ok(vec![])
        }
    }

    fn dkg_public_begin<R: RngCore + CryptoRng>(
        &mut self,
        rng: &mut R,
    ) -> Result<Vec<Message>, Error> {
        let mut msgs = vec![];
        let comms = self
            .signer
            .get_poly_commitments(&self.dkg_id.to_be_bytes(), rng);
        let comms = comms
            .iter()
            .map(|poly| (poly.id.id.get_u32(), poly.clone()))
            .collect();

        info!(
            signer_id = %self.signer_id,
            dkg_id = %self.dkg_id,
            "sending DkgPublicShares"
        );

        let kex_proof = DkgPublicShares::kex_prove(
            self.dkg_id,
            self.signer_id,
            &comms,
            &self.kex_private_key,
            rng,
        );
        let public_share = DkgPublicShares {
            dkg_id: self.dkg_id,
            signer_id: self.signer_id,
            comms,
            kex_public_key: self.kex_private_key * G,
            kex_proof,
        };

        let public_share = Message::DkgPublicShares(public_share);
        msgs.push(public_share);

        self.move_to(State::DkgPublicGather)?;
        Ok(msgs)
    }

    fn dkg_private_begin<R: RngCore + CryptoRng>(
        &mut self,
        dkg_private_begin: &DkgPrivateBegin,
        rng: &mut R,
    ) -> Result<Vec<Message>, Error> {
        if dkg_private_begin.dkg_id != self.dkg_id {
            warn!(
                signer_id = %self.signer_id,
                got = %dkg_private_begin.dkg_id,
                expected = %self.dkg_id,
                "DkgPrivateBegin dkg_id mismatch"
            );
            return Ok(vec![]);
        }
        // Refuse to send private shares unless the coordinator accepted the same public shares we
        // did.  An honest coordinator aborts before this point on any mismatch, so a mismatch here
        // means the coordinator is faulty or equivocating; sending nothing is the safe response.
        let public_shares_digest = self.public_shares_digest();
        if dkg_private_begin.public_shares_digest != public_shares_digest {
            warn!(
                signer_id = %self.signer_id,
                dkg_id = %self.dkg_id,
                "DkgPrivateBegin public_shares_digest does not match our accepted public shares, not sending private shares"
            );
            self.leave_dkg_round(rng)?;
            return Ok(vec![]);
        }
        let mut msgs = vec![];
        let mut private_shares = DkgPrivateShares {
            dkg_id: self.dkg_id,
            signer_id: self.signer_id,
            shares: Vec::new(),
        };
        let mut active_key_ids = HashSet::new();
        for signer_id in &dkg_private_begin.signer_ids {
            if let Some(key_ids) = self.public_keys.signer_key_ids.get(signer_id) {
                for key_id in key_ids {
                    active_key_ids.insert(*key_id);
                }
            }
        }

        self.dkg_private_begin_msg = Some(dkg_private_begin.clone());
        self.move_to(State::DkgPrivateDistribute)?;

        info!(
            signer_id = %self.signer_id,
            dkg_id = %self.dkg_id,
            "sending DkgPrivateShares"
        );

        trace!(
            "Signer {} shares {:?}",
            self.signer_id,
            &self.signer.get_shares()
        );
        for (party_id, shares) in &self.signer.get_shares() {
            debug!(
                "Signer {} addding dkg private share for party_id {party_id}",
                self.signer_id
            );
            // encrypt each share for the recipient
            let mut encrypted_shares = HashMap::new();

            for (dst_key_id, private_share) in shares {
                if active_key_ids.contains(dst_key_id) {
                    debug!("encrypting dkg private share for key_id {dst_key_id}");
                    let Some(kex_public_key) = self.kex_public_keys.get(dst_key_id) else {
                        error!("No KEX public key for key_id {dst_key_id}");
                        return Err(Error::MissingKexPublicKey(*dst_key_id));
                    };
                    let shared_secret = make_shared_secret(&self.kex_private_key, kex_public_key);
                    let encrypted_share = encrypt(&shared_secret, &private_share.to_bytes(), rng)?;

                    encrypted_shares.insert(*dst_key_id, encrypted_share);
                }
            }

            private_shares.shares.push((*party_id, encrypted_shares));
        }

        let private_shares = Message::DkgPrivateShares(private_shares);
        msgs.push(private_shares);

        self.move_to(State::DkgPrivateGather)?;
        Ok(msgs)
    }

    /// handle incoming DkgEndBegin
    pub fn dkg_end_begin(&mut self, dkg_end_begin: &DkgEndBegin) -> Result<Vec<Message>, Error> {
        self.accept_dkg_end_begin(dkg_end_begin);
        Ok(vec![])
    }

    /// Record the `DkgEndBegin` of the round in progress, and say whether it was that.  One for
    /// another round, or one that names an unknown signer, is ignored and changes nothing.
    fn accept_dkg_end_begin(&mut self, dkg_end_begin: &DkgEndBegin) -> bool {
        if dkg_end_begin.dkg_id != self.dkg_id {
            warn!(
                signer_id = %self.signer_id,
                got = %dkg_end_begin.dkg_id,
                expected = %self.dkg_id,
                "DkgEndBegin dkg_id mismatch"
            );
            return false;
        }
        // Reject any unknown signer IDs
        let unknown_ids: Vec<u32> = dkg_end_begin
            .signer_ids
            .iter()
            .filter(|id| !self.public_keys.signers.contains_key(*id))
            .copied()
            .collect();
        if !unknown_ids.is_empty() {
            warn!(
                signer_id = %self.signer_id,
                ?unknown_ids,
                "DkgEndBegin contains unknown signer_ids"
            );
            return false;
        }
        let num_keys: u32 = dkg_end_begin
            .signer_ids
            .iter()
            .filter_map(|id| self.public_keys.signer_key_ids.get(id))
            .map(|key_ids| key_ids.len() as u32)
            .sum();
        if num_keys < self.dkg_threshold {
            warn!(
                signer_id = %self.signer_id,
                num_keys,
                dkg_threshold = self.dkg_threshold,
                "DkgEndBegin below dkg_threshold"
            );
        }
        self.dkg_end_begin_msg = Some(dkg_end_begin.clone());

        info!(
            signer_id = %self.signer_id,
            dkg_id = %self.dkg_id,
            "received DkgEndBegin"
        );

        true
    }

    /// handle incoming DkgPublicShares
    pub fn dkg_public_share(
        &mut self,
        dkg_public_shares: &DkgPublicShares,
    ) -> Result<Vec<Message>, Error> {
        if dkg_public_shares.dkg_id != self.dkg_id {
            warn!(
                signer_id = %self.signer_id,
                got = %dkg_public_shares.dkg_id,
                expected = %self.dkg_id,
                "DkgPublicShares dkg_id mismatch"
            );
            return Ok(vec![]);
        }
        debug!(
            "received DkgPublicShares from signer {} {}/{}",
            dkg_public_shares.signer_id,
            self.commitments.len(),
            self.signer.get_num_parties(),
        );

        let signer_id = dkg_public_shares.signer_id;

        // check that the signer_id exists in the config
        let Some(_signer_public_key) = self.public_keys.signers.get(&signer_id) else {
            warn!(%signer_id, "No public key configured");
            return Ok(vec![]);
        };

        // A party has one polynomial commitment.  A message that names a party twice is refused
        // whole, as in the coordinators: the sender has not said which commitment is the party's.
        let mut party_ids = HashSet::new();
        for (party_id, _) in &dkg_public_shares.comms {
            if !SignerType::validate_party_id(
                signer_id,
                *party_id,
                &self.public_keys.signer_key_ids,
            ) {
                warn!(%signer_id, %party_id, "signer sent polynomial commitment for wrong party");
                return Ok(vec![]);
            }
            if !party_ids.insert(*party_id) {
                warn!(%signer_id, %party_id, "signer sent more than one polynomial commitment for a party");
                return Ok(vec![]);
            }
        }

        // If we already know which signers the coordinator accepted, discard others
        if let Some(pending) = &self.pending_public_shares_done {
            if !pending.signer_ids.contains(&signer_id) {
                debug!(%signer_id, "discarding DkgPublicShares from signer not in DkgPublicSharesDone");
                return Ok(vec![]);
            }
        }

        let have_shares = self
            .dkg_public_shares
            .contains_key(&dkg_public_shares.signer_id);

        if have_shares {
            info!(signer_id = %dkg_public_shares.signer_id, "received duplicate DkgPublicShares");
            return Ok(vec![]);
        }

        let Some(signer_key_ids) = self.public_keys.signer_key_ids.get(&signer_id) else {
            warn!(%signer_id, "No key_ids configured");
            return Ok(vec![]);
        };

        // The coordinators refuse the same messages.  A check added here must be added there too, or a
        // round that has such a message fails for everyone.
        if !dkg_public_shares.kex_verify() {
            warn!(signer_id = %dkg_public_shares.signer_id, "received DkgPublicShares with invalid kex_proof");
            return Ok(vec![]);
        }

        for key_id in signer_key_ids {
            self.kex_public_keys
                .insert(*key_id, dkg_public_shares.kex_public_key);
        }

        self.dkg_public_shares
            .insert(dkg_public_shares.signer_id, dkg_public_shares.clone());

        // If DkgPublicSharesDone arrived before this share, check if we now have everything
        if let Some(pending) = self.pending_public_shares_done.take() {
            if pending
                .signer_ids
                .iter()
                .all(|id| self.dkg_public_shares.contains_key(id))
            {
                let ack = DkgPublicSharesDoneAck {
                    dkg_id: self.dkg_id,
                    signer_id: self.signer_id,
                    public_shares_digest: self.public_shares_digest(),
                };
                self.move_to(State::DkgPublicSharesDoneAck)?;
                return Ok(vec![Message::DkgPublicSharesDoneAck(ack)]);
            }
            self.pending_public_shares_done = Some(pending);
        }
        Ok(vec![])
    }

    /// handle incoming DkgPrivateShares
    pub fn dkg_private_shares<R: RngCore + CryptoRng>(
        &mut self,
        dkg_private_shares: &DkgPrivateShares,
        rng: &mut R,
    ) -> Result<Vec<Message>, Error> {
        if dkg_private_shares.dkg_id != self.dkg_id {
            warn!(
                signer_id = %self.signer_id,
                got = %dkg_private_shares.dkg_id,
                expected = %self.dkg_id,
                "DkgPrivateShares dkg_id mismatch"
            );
            return Ok(vec![]);
        }
        // go ahead and decrypt here, since we know the signer_id and hence the pubkey of the sender
        let src_signer_id = dkg_private_shares.signer_id;

        // check that the signer_id exists in the config
        let Some(_signer_public_key) = self.public_keys.signers.get(&src_signer_id) else {
            warn!(%src_signer_id, "No public key configured");
            return Ok(vec![]);
        };

        let Ok(kex_public_key) = self.get_kex_public_key(src_signer_id) else {
            return Ok(vec![]);
        };

        // The coordinators refuse the same messages, in `private_shares_refusal`.  A check added
        // here must be added there too, or a round that has such a message fails for everyone.
        let mut party_ids = HashSet::new();
        for (party_id, _shares) in &dkg_private_shares.shares {
            if !SignerType::validate_party_id(
                src_signer_id,
                *party_id,
                &self.public_keys.signer_key_ids,
            ) {
                warn!("Signer {src_signer_id} sent private shares for party {party_id}, which it doesn't own");
                return Ok(vec![]);
            }
            if !party_ids.insert(*party_id) {
                warn!("Signer {src_signer_id} sent private shares for party {party_id} twice");
                return Ok(vec![]);
            }
        }

        // If we already know which signers the coordinator accepted, discard others
        if let Some(pending) = &self.pending_private_shares_done {
            if !pending.signer_ids.contains(&src_signer_id) {
                debug!(%src_signer_id, "discarding DkgPrivateShares from signer not in DkgPrivateSharesDone");
                return Ok(vec![]);
            }
        }

        if self.dkg_private_shares.contains_key(&src_signer_id) {
            info!(signer_id = %dkg_private_shares.signer_id, "received duplicate DkgPrivateShares");
            return Ok(vec![]);
        }

        self.dkg_private_shares
            .insert(src_signer_id, dkg_private_shares.clone());

        // make a HashSet of our key_ids so we can quickly query them
        let key_ids: HashSet<u32> = self.signer.get_key_ids().into_iter().collect();

        let shared_key = self.kex_private_key * kex_public_key;
        let shared_secret = make_shared_secret(&self.kex_private_key, &kex_public_key);

        for (src_id, shares) in &dkg_private_shares.shares {
            let mut decrypted_shares = HashMap::new();
            for (dst_key_id, bytes) in shares {
                if key_ids.contains(dst_key_id) {
                    match decrypt(&shared_secret, bytes) {
                        Ok(plain) => match Scalar::try_from(&plain[..]) {
                            Ok(s) => {
                                decrypted_shares.insert(*dst_key_id, s);
                            }
                            Err(e) => {
                                warn!("Failed to parse Scalar for dkg private share from src_id {src_id} to dst_id {dst_key_id}: {e:?}");
                                self.invalid_private_shares.insert(
                                    src_signer_id,
                                    self.make_bad_private_share(src_signer_id, rng)?,
                                );
                            }
                        },
                        Err(e) => {
                            warn!("Failed to decrypt dkg private share from src_id {src_id} to dst_id {dst_key_id}: {e:?}");
                            self.invalid_private_shares.insert(
                                src_signer_id,
                                self.make_bad_private_share(src_signer_id, rng)?,
                            );
                        }
                    }
                }
            }
            self.decrypted_shares.insert(*src_id, decrypted_shares);
            self.decryption_keys
                .insert(*src_id, (dkg_private_shares.signer_id, shared_key));
        }
        debug!(
            "received DkgPrivateShares from signer {} {}/{}",
            dkg_private_shares.signer_id,
            self.decrypted_shares.len(),
            self.signer.get_num_parties(),
        );

        // If DkgPrivateSharesDone arrived before this share, check if we now have everything
        if let Some(pending) = self.pending_private_shares_done.take() {
            if pending
                .signer_ids
                .iter()
                .all(|id| self.dkg_private_shares.contains_key(id))
            {
                let ack = DkgPrivateSharesDoneAck {
                    dkg_id: self.dkg_id,
                    signer_id: self.signer_id,
                    private_shares_digest: self.private_shares_digest(),
                };
                self.move_to(State::DkgPrivateSharesDoneAck)?;
                return Ok(vec![Message::DkgPrivateSharesDoneAck(ack)]);
            }
            self.pending_private_shares_done = Some(pending);
        }
        Ok(vec![])
    }

    fn get_kex_public_key(&self, signer_id: u32) -> Result<Point, Error> {
        let Some(signer_key_ids) = self.public_keys.signer_key_ids.get(&signer_id) else {
            warn!(%signer_id, "No key_ids configured");
            return Err(Error::Config(ConfigError::InvalidSignerId(signer_id)));
        };

        let Some(signer_key_id) = signer_key_ids.iter().next() else {
            warn!(%signer_id, "No key_ids configured");
            return Err(Error::Config(ConfigError::InvalidSignerId(signer_id)));
        };

        let Some(kex_public_key) = self.kex_public_keys.get(signer_key_id) else {
            warn!(%signer_id, %signer_key_id, "No KEX public key configured");
            return Err(Error::MissingKexPublicKey(*signer_key_id));
        };

        Ok(*kex_public_key)
    }

    #[allow(non_snake_case)]
    fn make_bad_private_share<R: RngCore + CryptoRng>(
        &self,
        signer_id: u32,
        rng: &mut R,
    ) -> Result<BadPrivateShare, Error> {
        let a = self.kex_private_key;
        let A = a * G;
        let B = self.get_kex_public_key(signer_id)?;
        let K = a * B;
        let tuple_proof = TupleProof::new(&a, &A, &B, &K, rng);

        Ok(BadPrivateShare {
            shared_key: K,
            tuple_proof,
        })
    }
}

impl<SignerType: SignerTrait> StateMachine<State, Error> for Signer<SignerType> {
    fn move_to(&mut self, state: State) -> Result<(), Error> {
        self.can_move_to(&state)?;
        self.state = state;
        Ok(())
    }

    fn can_move_to(&self, state: &State) -> Result<(), Error> {
        let prev_state = &self.state;
        let accepted = match state {
            State::Idle => true,
            // DkgBegin can restart from any state
            State::DkgPublicDistribute => matches!(
                prev_state,
                State::Idle
                    | State::DkgPublicDistribute
                    | State::DkgPublicGather
                    | State::DkgPublicSharesDoneAck
                    | State::DkgPrivateDistribute
                    | State::DkgPrivateGather
                    | State::DkgPrivateSharesDoneAck
            ),
            State::DkgPublicGather => prev_state == &State::DkgPublicDistribute,
            State::DkgPublicSharesDoneAck => prev_state == &State::DkgPublicGather,
            State::DkgPrivateDistribute => prev_state == &State::DkgPublicSharesDoneAck,
            State::DkgPrivateGather => prev_state == &State::DkgPrivateDistribute,
            State::DkgPrivateSharesDoneAck => prev_state == &State::DkgPrivateGather,
            State::SignGather => prev_state == &State::Idle || prev_state == &State::SignGather,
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
#[cfg(test)]
/// Test module for signer functionality
pub mod test {
    use super::*;
    #[cfg(feature = "with_v1")]
    use crate::v1;
    use crate::{
        common::PolyCommitment,
        curve::{ecdsa, scalar::Scalar},
        net::{
            DkgBegin, DkgEndBegin, DkgPrivateBegin, DkgPrivateSharesDone, DkgPublicShares,
            DkgPublicSharesDone, DkgStatus, Message, WIRE_VERSION,
        },
        schnorr::ID,
        state_machine::{
            signer::{ConfigError, Error, Signer, State as SignerState},
            PublicKeys,
        },
        traits::Signer as SignerTrait,
        v2,
    };
    use rand_core::OsRng;

    use hashbrown::HashSet;

    #[test]
    #[cfg(feature = "with_v1")]
    fn signing_uses_up_the_nonces_v1() {
        signing_uses_up_the_nonces::<v1::Aggregator, v1::Signer>();
    }

    #[test]
    fn signing_uses_up_the_nonces_v2() {
        signing_uses_up_the_nonces::<v2::Aggregator, v2::Signer>();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn load_bad_signer_v1() {
        load_bad_signer::<v1::Aggregator, v1::Signer>();
    }

    #[test]
    fn load_bad_signer_v2() {
        load_bad_signer::<v2::Aggregator, v2::Signer>();
    }

    /// A signer that can't be loaded is an error, for the current key and for the previous one
    fn load_bad_signer<Aggregator: crate::traits::Aggregator, SignerType: SignerTrait>() {
        use crate::errors::LoadError;
        use crate::state_machine::coordinator::{
            frost::Coordinator as FrostCoordinator, test::run_dkg,
        };

        let (_, mut signers) = run_dkg::<FrostCoordinator<Aggregator>, SignerType>(3, 2);
        signers[0].previous_key = Some(super::PreviousKey {
            dkg_id: 0,
            signer: signers[0].signer.clone(),
            last_sign_round: None,
        });
        let good = signers[0].save();
        assert!(Signer::<SignerType>::load(&good).unwrap() == signers[0]);

        let mut bad = good.signer.clone();
        bad.parties[0].1.private_keys[0].0 = 99;

        let mut state = good.clone();
        state.signer = bad.clone();
        assert!(matches!(
            Signer::<SignerType>::load(&state),
            Err(Error::Load(LoadError::PrivateKeys(_)))
        ));
        let mut state = good;
        state.previous_key.as_mut().unwrap().signer = bad;
        assert!(matches!(
            Signer::<SignerType>::load(&state),
            Err(Error::Load(LoadError::PrivateKeys(_)))
        ));
    }

    /// A signature share replaces the nonces it used and forgets the round they were sent for.
    /// The signer is `Idle` by then as well, but a nonce must never go into two shares, so each of
    /// the three is checked here.
    fn signing_uses_up_the_nonces<
        Aggregator: crate::traits::Aggregator,
        SignerType: SignerTrait,
    >() {
        use crate::net::SignatureType;
        use crate::state_machine::coordinator::{
            frost::Coordinator as FrostCoordinator, test::run_dkg, Coordinator as CoordinatorTrait,
        };

        let mut rng = OsRng;
        let (mut coordinators, mut signers) =
            run_dkg::<FrostCoordinator<Aggregator>, SignerType>(5, 2);
        let request = coordinators[0]
            .start_signing_round(b"message", SignatureType::Frost, None)
            .unwrap();
        let mut share_request = None;
        for signer in signers.iter_mut() {
            let replies = signer
                .process_inbound_messages(std::slice::from_ref(&request), &mut rng)
                .unwrap();
            assert!(signer.nonce_round.is_some());
            let (outbound, _) = coordinators[0].process(&replies[0]).unwrap();
            share_request = share_request.or(outbound);
        }
        let share_request = share_request.expect("the coordinator has enough nonces");

        let nonces = |signer: &Signer<SignerType>| -> Vec<_> {
            let parties = signer.signer.save().parties;
            parties.into_iter().map(|(_, party)| party.nonce).collect()
        };
        let mut shares = 0;
        for signer in signers.iter_mut() {
            let used = nonces(signer);
            let replies = signer.process(&share_request, &mut rng).unwrap();
            assert!(signer.nonce_round.is_none());
            assert_eq!(signer.state, SignerState::Idle);
            // a signer that was not chosen sends no share
            if !replies.is_empty() {
                shares += 1;
                assert!(nonces(signer).iter().all(|nonce| !used.contains(nonce)));
            }
        }
        assert!(shares > 0);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn saved_sign_gather_state_set_to_idle_makes_a_new_nonce_v1() {
        saved_sign_gather_state_set_to_idle_makes_a_new_nonce::<v1::Aggregator, v1::Signer>();
    }

    #[test]
    fn saved_sign_gather_state_set_to_idle_makes_a_new_nonce_v2() {
        saved_sign_gather_state_set_to_idle_makes_a_new_nonce::<v2::Aggregator, v2::Signer>();
    }

    /// What the documentation of `SavedState` says about a state saved between a nonce response
    /// and the signature share that uses it: a signer loaded from it signs with the saved nonce,
    /// and with `state` set back to `Idle` it does not, and makes a new nonce instead.
    fn saved_sign_gather_state_set_to_idle_makes_a_new_nonce<
        Aggregator: crate::traits::Aggregator,
        SignerType: SignerTrait,
    >() {
        use crate::net::SignatureType;
        use crate::state_machine::coordinator::{
            frost::Coordinator as FrostCoordinator, test::run_dkg, Coordinator as CoordinatorTrait,
        };

        let mut rng = OsRng;
        let (mut coordinators, mut signers) =
            run_dkg::<FrostCoordinator<Aggregator>, SignerType>(5, 2);
        coordinators.truncate(1);

        // Every signer answers the nonce request and waits for the signature share request, which
        // the coordinator sends once it has the last answer
        let nonce_request = coordinators[0]
            .start_signing_round(b"message", SignatureType::Frost, None)
            .unwrap();
        let mut saved = None;
        let mut share_request = None;
        for signer in signers.iter_mut() {
            let replies = signer
                .process_inbound_messages(std::slice::from_ref(&nonce_request), &mut rng)
                .unwrap();
            assert_eq!(replies.len(), 1);
            if signer.signer_id == 0 {
                saved = Some(signer.save());
            }
            let (outbound, result) = coordinators[0].process(&replies[0]).unwrap();
            assert!(result.is_none(), "{result:?}");
            if outbound.is_some() {
                share_request = outbound;
            }
        }
        let mut saved = saved.expect("signer 0 exists");
        assert_eq!(saved.state, SignerState::SignGather);
        let share_request = share_request.expect("the coordinator has every nonce");
        let Message::SignatureShareRequest(request) = &share_request.msg else {
            panic!(
                "expected a SignatureShareRequest, got {:?}",
                share_request.msg
            );
        };
        let saved_nonces = request
            .nonce_responses
            .iter()
            .find(|response| response.signer_id == 0)
            .expect("signer 0 is in the signing set")
            .nonces
            .clone();

        // Loaded as saved, the signer answers this request, so it signs with the saved nonce
        let mut as_saved = Signer::<SignerType>::load(&saved).unwrap();
        let replies = as_saved
            .process_inbound_messages(std::slice::from_ref(&share_request), &mut rng)
            .unwrap();
        assert!(
            matches!(replies.as_slice(), [packet] if matches!(packet.msg, Message::SignatureShareResponse(_))),
            "a signer loaded in SignGather signs: {replies:?}"
        );

        // Set back to Idle before loading, it ignores the same request
        saved.state = SignerState::Idle;
        let mut set_to_idle = Signer::<SignerType>::load(&saved).unwrap();
        let replies = set_to_idle
            .process_inbound_messages(std::slice::from_ref(&share_request), &mut rng)
            .unwrap();
        assert!(
            replies.is_empty(),
            "a signer loaded in Idle must not sign: {replies:?}"
        );

        // and it makes a new nonce when the coordinator asks again, in a new signing round
        coordinators[0].reset();
        let nonce_request = coordinators[0]
            .start_signing_round(b"message", SignatureType::Frost, None)
            .unwrap();
        let replies = set_to_idle
            .process_inbound_messages(std::slice::from_ref(&nonce_request), &mut rng)
            .unwrap();
        let [packet] = replies.as_slice() else {
            panic!("expected one NonceResponse, got {replies:?}");
        };
        let Message::NonceResponse(response) = &packet.msg else {
            panic!("expected a NonceResponse, got {:?}", packet.msg);
        };
        assert_ne!(response.nonces, saved_nonces);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn bad_config_v1() {
        bad_config::<v1::Signer>();
    }

    #[test]
    fn bad_config_v2() {
        bad_config::<v2::Signer>();
    }

    fn bad_config<SignerType: SignerTrait>() {
        let mut rng = OsRng;

        // more signers than keys
        assert!(matches!(
            Signer::<SignerType>::new(
                1,
                1,
                2,
                1,
                0,
                vec![1],
                Default::default(),
                Default::default(),
                &mut rng,
            ),
            Err(Error::Config(ConfigError::InsufficientKeys))
        ));

        // threshold == 0
        assert!(matches!(
            Signer::<SignerType>::new(
                0,
                1,
                4,
                4,
                0,
                vec![1],
                Default::default(),
                Default::default(),
                &mut rng,
            ),
            Err(Error::Config(ConfigError::InvalidThreshold))
        ));

        // dkg_threshold == 0
        assert!(matches!(
            Signer::<SignerType>::new(
                1,
                0,
                4,
                4,
                0,
                vec![1],
                Default::default(),
                Default::default(),
                &mut rng,
            ),
            Err(Error::Config(ConfigError::InvalidThreshold))
        ));

        // threshold > total_keys
        assert!(matches!(
            Signer::<SignerType>::new(
                5,
                5,
                4,
                4,
                0,
                vec![1],
                Default::default(),
                Default::default(),
                &mut rng,
            ),
            Err(Error::Config(ConfigError::InvalidThreshold))
        ));

        // dkg_threshold < threshold
        assert!(matches!(
            Signer::<SignerType>::new(
                2,
                1,
                4,
                4,
                0,
                vec![1],
                Default::default(),
                Default::default(),
                &mut rng,
            ),
            Err(Error::Config(ConfigError::InvalidThreshold))
        ));

        // signer_id >= num_signers
        assert!(matches!(
            Signer::<SignerType>::new(
                2,
                2,
                4,
                4,
                4,
                vec![1],
                Default::default(),
                Default::default(),
                &mut rng,
            ),
            Err(Error::Config(ConfigError::InvalidSignerId(4)))
        ));

        // key_id == 0
        assert!(matches!(
            Signer::<SignerType>::new(
                2,
                2,
                4,
                4,
                0,
                vec![0],
                Default::default(),
                Default::default(),
                &mut rng,
            ),
            Err(Error::Config(ConfigError::InvalidKeyId(0)))
        ));

        // key_id > num_keys
        assert!(matches!(
            Signer::<SignerType>::new(
                2,
                2,
                4,
                4,
                0,
                vec![5],
                Default::default(),
                Default::default(),
                &mut rng,
            ),
            Err(Error::Config(ConfigError::InvalidKeyId(5)))
        ));

        // public_keys: key_id == 0
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn dkg_public_share_v1() {
        dkg_public_share::<v1::Signer>();
    }

    #[test]
    fn dkg_public_share_v2() {
        dkg_public_share::<v2::Signer>();
    }

    fn dkg_public_share<SignerType: SignerTrait>() {
        let ctx = 0u64.to_be_bytes();
        let mut rng = OsRng;
        let private_key = Scalar::random(&mut rng);
        let public_key = ecdsa::PublicKey::new(&private_key).unwrap();
        let mut public_keys: PublicKeys = Default::default();
        let mut key_ids = HashSet::new();

        public_keys.signers.insert(0, public_key);
        public_keys.key_ids.insert(1, public_key);

        key_ids.insert(1);
        public_keys.signer_key_ids.insert(0, key_ids);

        let mut signer =
            Signer::<SignerType>::new(1, 1, 1, 1, 0, vec![1], private_key, public_keys, &mut rng)
                .unwrap();
        let comms: Vec<(u32, PolyCommitment)> = signer
            .signer
            .get_poly_commitments(&ctx, &mut rng)
            .iter()
            .map(|comm| (comm.id.id.get_u32(), comm.clone()))
            .collect();
        let kex_private_key = Scalar::random(&mut rng);

        // a message that names a party twice is refused, whether or not the commitments differ,
        // and does not stop the sender's proper message from being accepted
        let (party_id, comm) = comms[0].clone();
        let mut other = comm.clone();
        other.poly[0] += G;
        for repeated in [comm, other] {
            let mut comms = comms.clone();
            comms.push((party_id, repeated));
            let kex_proof = DkgPublicShares::kex_prove(0, 0, &comms, &kex_private_key, &mut rng);
            let public_share = DkgPublicShares {
                dkg_id: 0,
                signer_id: 0,
                comms,
                kex_public_key: Point::from(kex_private_key),
                kex_proof,
            };
            assert!(public_share.kex_verify());
            let before = signer.clone();
            assert!(signer.dkg_public_share(&public_share).unwrap().is_empty());
            assert_eq!(signer, before);
        }

        let kex_proof = DkgPublicShares::kex_prove(0, 0, &comms, &kex_private_key, &mut rng);
        let public_share = DkgPublicShares {
            dkg_id: 0,
            signer_id: 0,
            comms: comms.clone(),
            kex_public_key: Point::from(kex_private_key),
            kex_proof: kex_proof.clone(),
        };
        signer.dkg_public_share(&public_share).unwrap();
        assert_eq!(1, signer.dkg_public_shares.len());

        // check that a duplicate public share is ignored
        let dup_public_share = DkgPublicShares {
            dkg_id: 0,
            signer_id: 0,
            comms: comms.clone(),
            kex_public_key: Point::from(kex_private_key),
            kex_proof: kex_proof.clone(),
        };
        signer.dkg_public_share(&dup_public_share).unwrap();
        assert_eq!(1, signer.dkg_public_shares.len());
        assert_eq!(
            public_share,
            signer.dkg_public_shares.iter().next().unwrap().1.clone()
        );
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn public_shares_done_v1() {
        public_shares_done::<v1::Signer>();
    }

    #[test]
    fn public_shares_done_v2() {
        public_shares_done::<v2::Signer>();
    }

    fn public_shares_done<SignerType: SignerTrait>() {
        let ctx = 0u64.to_be_bytes();
        let mut rng = OsRng;
        let mut signer = Signer::<SignerType>::new(
            1,
            1,
            1,
            1,
            0,
            vec![1],
            Default::default(),
            Default::default(),
            &mut rng,
        )
        .unwrap();
        // publich_shares_done starts out as false
        assert!(!signer.public_shares_done());

        // meet the conditions for all public keys received
        signer.state = SignerState::DkgPublicGather;
        signer.commitments.insert(
            1,
            PolyCommitment {
                id: ID::new(&Scalar::new(), &Scalar::new(), &ctx, &mut rng),
                poly: vec![],
            },
        );

        // public_shares_done should be true
        assert!(signer.public_shares_done());
    }

    #[test]
    #[cfg(feature = "with_v1")]
    /// test basic insertion and detection of duplicates for DkgPrivateShares for v1
    fn dkg_private_share_v1() {
        let mut rng = OsRng;

        let private_key = Scalar::random(&mut rng);
        let public_key = ecdsa::PublicKey::new(&private_key).unwrap();
        let private_key2 = Scalar::random(&mut rng);
        let public_key2 = ecdsa::PublicKey::new(&private_key2).unwrap();
        let mut public_keys: PublicKeys = Default::default();
        let kex_private_key = Scalar::random(&mut rng);
        let kex_public_key = Point::from(&kex_private_key);

        public_keys.signers.insert(0, public_key);
        public_keys.signers.insert(1, public_key2);
        public_keys.key_ids.insert(1, public_key);
        public_keys.key_ids.insert(2, public_key2);

        let mut key_ids = HashSet::new();
        key_ids.insert(1);
        public_keys.signer_key_ids.insert(0, key_ids);

        let mut key_ids2 = HashSet::new();
        key_ids2.insert(2);
        public_keys.signer_key_ids.insert(1, key_ids2);

        let mut signer =
            Signer::<v1::Signer>::new(1, 1, 2, 2, 0, vec![1], private_key, public_keys, &mut rng)
                .unwrap();

        let kex_proof = DkgPublicShares::kex_prove(0, 1, &vec![], &kex_private_key, &mut rng);
        let public_share = DkgPublicShares {
            dkg_id: 0,
            signer_id: 1,
            comms: vec![],
            kex_public_key,
            kex_proof: kex_proof.clone(),
        };
        signer.dkg_public_share(&public_share).unwrap();
        assert_eq!(1, signer.dkg_public_shares.len());

        let private_share = DkgPrivateShares {
            dkg_id: 0,
            signer_id: 1,
            shares: vec![(2, HashMap::new())],
        };
        signer.dkg_private_shares(&private_share, &mut rng).unwrap();
        assert_eq!(1, signer.dkg_private_shares.len());

        // check that a duplicate private share is ignored
        let dup_private_share = DkgPrivateShares {
            dkg_id: 0,
            signer_id: 1,
            shares: vec![(2, HashMap::new())],
        };
        signer
            .dkg_private_shares(&dup_private_share, &mut rng)
            .unwrap();
        assert_eq!(1, signer.dkg_private_shares.len());
        assert_eq!(
            private_share,
            signer.dkg_private_shares.iter().next().unwrap().1.clone()
        );
    }

    #[test]
    /// test basic insertion and detection of duplicates for DkgPrivateShares for v2
    fn dkg_private_share_v2() {
        let mut rng = OsRng;

        let private_key = Scalar::random(&mut rng);
        let public_key = ecdsa::PublicKey::new(&private_key).unwrap();
        let private_key2 = Scalar::random(&mut rng);
        let public_key2 = ecdsa::PublicKey::new(&private_key2).unwrap();
        let mut public_keys: PublicKeys = Default::default();
        let kex_private_key = Scalar::random(&mut rng);
        let kex_public_key = Point::from(&kex_private_key);

        public_keys.signers.insert(0, public_key);
        public_keys.signers.insert(1, public_key2);
        public_keys.key_ids.insert(1, public_key);
        public_keys.key_ids.insert(2, public_key2);

        let mut key_ids = HashSet::new();
        key_ids.insert(1);
        public_keys.signer_key_ids.insert(0, key_ids);

        let mut key_ids2 = HashSet::new();
        key_ids2.insert(2);
        public_keys.signer_key_ids.insert(1, key_ids2);

        let mut signer =
            Signer::<v2::Signer>::new(1, 1, 2, 2, 0, vec![1], private_key, public_keys, &mut rng)
                .unwrap();

        let kex_proof = DkgPublicShares::kex_prove(0, 1, &vec![], &kex_private_key, &mut rng);
        let public_share = DkgPublicShares {
            dkg_id: 0,
            signer_id: 1,
            comms: vec![],
            kex_public_key,
            kex_proof: kex_proof.clone(),
        };
        signer.dkg_public_share(&public_share).unwrap();
        assert_eq!(1, signer.dkg_public_shares.len());

        let private_share = DkgPrivateShares {
            dkg_id: 0,
            signer_id: 1,
            shares: vec![(1, HashMap::new())],
        };
        signer.dkg_private_shares(&private_share, &mut rng).unwrap();
        assert_eq!(1, signer.dkg_private_shares.len());

        // check that a duplicate private share is ignored
        let dup_private_share = DkgPrivateShares {
            dkg_id: 0,
            signer_id: 1,
            shares: vec![(1, HashMap::new())],
        };
        signer
            .dkg_private_shares(&dup_private_share, &mut rng)
            .unwrap();
        assert_eq!(1, signer.dkg_private_shares.len());
        assert_eq!(
            private_share,
            signer.dkg_private_shares.iter().next().unwrap().1.clone()
        );
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn can_dkg_end_v1() {
        can_dkg_end::<v1::Signer>();
    }

    #[test]
    fn can_dkg_end_v2() {
        can_dkg_end::<v2::Signer>();
    }

    fn can_dkg_end<SignerType: SignerTrait>() {
        let mut rng = OsRng;
        let private_key = Scalar::random(&mut rng);
        let public_key = ecdsa::PublicKey::new(&private_key).unwrap();
        let mut public_keys: PublicKeys = Default::default();
        let mut key_ids = HashSet::new();

        public_keys.signers.insert(0, public_key);
        public_keys.key_ids.insert(1, public_key);

        key_ids.insert(1);
        public_keys.signer_key_ids.insert(0, key_ids);

        let mut signer =
            Signer::<SignerType>::new(1, 1, 1, 1, 0, vec![1], private_key, public_keys, &mut rng)
                .unwrap();
        signer.verify_packet_sigs = false;
        // can_dkg_end starts out as false
        assert!(!signer.can_dkg_end());

        // meet the conditions for DKG_END
        let dkg_begin = Message::DkgBegin(DkgBegin {
            dkg_id: 1,
            key_dkg_id: None,
        });
        let dkg_begin_packet = Packet {
            version: WIRE_VERSION,
            msg: dkg_begin,
            sig: vec![],
        };
        let dkg_public_shares = signer
            .process(&dkg_begin_packet, &mut rng)
            .expect("failed to process DkgBegin");
        let dkg_public_shares_packet = Packet {
            version: WIRE_VERSION,
            msg: dkg_public_shares[0].clone(),
            sig: vec![],
        };
        let _ = signer
            .process(&dkg_public_shares_packet, &mut rng)
            .expect("failed to process DkgPublicShares");
        // coordinator signals all public shares received; signer moves to DkgPublicSharesDoneAck
        let dkg_public_shares_done = Message::DkgPublicSharesDone(DkgPublicSharesDone {
            dkg_id: 1,
            signer_ids: vec![0],
        });
        let dkg_public_shares_done_packet = Packet {
            version: WIRE_VERSION,
            msg: dkg_public_shares_done,
            sig: vec![],
        };
        let _ = signer
            .process(&dkg_public_shares_done_packet, &mut rng)
            .expect("failed to process DkgPublicSharesDone");
        let dkg_private_begin = Message::DkgPrivateBegin(DkgPrivateBegin {
            dkg_id: 1,
            signer_ids: vec![0],
            key_ids: vec![],
            public_shares_digest: dkg_public_shares_digest(1, &signer.dkg_public_shares),
        });
        let dkg_private_begin_packet = Packet {
            version: WIRE_VERSION,
            msg: dkg_private_begin,
            sig: vec![],
        };
        let dkg_private_shares = signer
            .process(&dkg_private_begin_packet, &mut rng)
            .expect("failed to process DkgPrivateBegin");
        let dkg_private_shares_packet = Packet {
            version: WIRE_VERSION,
            msg: dkg_private_shares[0].clone(),
            sig: vec![],
        };
        let _ = signer
            .process(&dkg_private_shares_packet, &mut rng)
            .expect("failed to process DkgPrivateShares");
        // coordinator signals all private shares received; signer moves to DkgPrivateSharesDoneAck
        let dkg_private_shares_done = Message::DkgPrivateSharesDone(DkgPrivateSharesDone {
            dkg_id: 1,
            signer_ids: vec![0],
        });
        let dkg_private_shares_done_packet = Packet {
            version: WIRE_VERSION,
            msg: dkg_private_shares_done,
            sig: vec![],
        };
        let _ = signer
            .process(&dkg_private_shares_done_packet, &mut rng)
            .expect("failed to process DkgPrivateSharesDone");
        let dkg_end_begin = DkgEndBegin {
            dkg_id: 1,
            signer_ids: vec![0],
            key_ids: vec![],
            private_shares_digest: dkg_private_shares_digest(1, &signer.dkg_private_shares),
        };
        let _ = signer
            .dkg_end_begin(&dkg_end_begin)
            .expect("failed to process DkgPrivateShares");

        // can_dkg_end should be true
        assert!(signer.can_dkg_end());
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn dkg_ended_v1() {
        dkg_ended::<v1::Signer>();
    }

    #[test]
    fn dkg_ended_v2() {
        dkg_ended::<v2::Signer>();
    }

    fn dkg_ended<SignerType: SignerTrait>() {
        let mut rng = OsRng;
        let mut signer = Signer::<SignerType>::new(
            1,
            1,
            1,
            1,
            0,
            vec![1],
            Default::default(),
            Default::default(),
            &mut rng,
        )
        .unwrap();

        let Ok(Message::DkgEnd(dkg_end)) = signer.dkg_ended(&mut rng) else {
            panic!("Unexpected Error");
        };
        assert!(
            matches!(dkg_end.status, DkgStatus::Failure(_)),
            "Expected DkgStatus::Failure"
        );
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn signer_left_out_of_dkg_end_begin_does_not_complete_v1() {
        signer_left_out_of_dkg_end_begin_does_not_complete::<v1::Aggregator, v1::Signer>();
    }

    #[test]
    fn signer_left_out_of_dkg_end_begin_does_not_complete_v2() {
        signer_left_out_of_dkg_end_begin_does_not_complete::<v2::Aggregator, v2::Signer>();
    }

    /// The key is computed over the signers listed in DkgEndBegin.  A signer the coordinator left
    /// out of that list is not part of the round: it must not compute key shares from the other
    /// signers' polynomials, and it must not consider DKG completed.
    fn signer_left_out_of_dkg_end_begin_does_not_complete<
        Aggregator: crate::traits::Aggregator,
        SignerType: SignerTrait,
    >() {
        use crate::state_machine::coordinator::{
            frost::Coordinator as FrostCoordinator,
            test::{feedback_messages, setup},
            Coordinator as CoordinatorTrait,
        };

        let (mut coordinators, mut signers) =
            setup::<FrostCoordinator<Aggregator>, SignerType>(10, 2);
        let mut rng = OsRng;
        let left_out: u32 = 0;
        let included: u32 = 1;

        // Run DKG up to the message that fixes the set of signers the key is computed over
        let begin = coordinators[0].start_dkg_round(None).unwrap();
        let mut outbound = vec![begin];
        for _ in 0..4 {
            let (next, results) = feedback_messages(&mut coordinators, &mut signers, &outbound);
            assert!(results.is_empty(), "{results:?}");
            outbound = next;
        }
        assert_eq!(outbound.len(), 1);
        let mut end_begin = outbound[0].clone();
        let Message::DkgEndBegin(ref mut msg) = end_begin.msg else {
            panic!("expected DkgEndBegin, got {:?}", end_begin.msg);
        };
        assert!(msg.signer_ids.contains(&left_out));

        // A coordinator that leaves one signer out of the final set; dkg_threshold is still met
        msg.signer_ids.retain(|id| *id != left_out);

        // A signer that is in the list accepts this message and completes, so nothing else
        // about it is at fault
        let signer = &mut signers[included as usize];
        assert_eq!(signer.signer_id, included);
        let replies = signer
            .process_inbound_messages(std::slice::from_ref(&end_begin), &mut rng)
            .unwrap();
        assert_eq!(replies.len(), 1);
        assert!(
            matches!(&replies[0].msg, Message::DkgEnd(dkg_end) if matches!(dkg_end.status, DkgStatus::Success)),
            "a listed signer must complete: {:?}",
            replies[0].msg
        );
        assert_eq!(signer.key_dkg_id, Some(signer.dkg_id));

        // The signer that was left out does not
        let signer = &mut signers[left_out as usize];
        assert_eq!(signer.signer_id, left_out);
        let replies = signer
            .process_inbound_messages(std::slice::from_ref(&end_begin), &mut rng)
            .unwrap();
        assert_eq!(replies.len(), 1);
        assert!(
            matches!(&replies[0].msg, Message::DkgEnd(dkg_end) if matches!(dkg_end.status, DkgStatus::Failure(_))),
            "a signer left out of DkgEndBegin must not report success: {:?}",
            replies[0].msg
        );
        assert!(
            signer.key_dkg_id.is_none(),
            "a signer left out of DkgEndBegin must not complete DKG"
        );
        assert_eq!(signer.state, SignerState::Idle);
    }

    /// The ways a signer leaves a DKG round
    #[derive(Clone, Copy, Debug, PartialEq)]
    enum Leave {
        LeftOutOfPublicSharesDone,
        PrivateBeginDigestMismatch,
        LeftOutOfPrivateSharesDone,
        SigningRequest,
        Failed,
        Completed,
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn leaving_a_dkg_round_drops_it_v1() {
        leaving_a_dkg_round_drops_it::<v1::Signer>();
    }

    #[test]
    fn leaving_a_dkg_round_drops_it_v2() {
        leaving_a_dkg_round_drops_it::<v2::Signer>();
    }

    /// However a signer leaves a DKG round, it keeps nothing of the round: no private polynomial,
    /// no private shares or the keys that decrypted them, none of the round's messages, and not
    /// the key exchange key it used.  The key it held is untouched.
    fn leaving_a_dkg_round_drops_it<SignerType: SignerTrait>() {
        use crate::net::{NonceRequest, SignatureType};

        let mut rng = OsRng;
        let private_key = Scalar::random(&mut rng);
        let public_key = ecdsa::PublicKey::new(&private_key).unwrap();
        let mut public_keys: PublicKeys = Default::default();
        public_keys.signers.insert(0, public_key);
        public_keys.key_ids.insert(1, public_key);
        public_keys.signer_key_ids.insert(0, HashSet::from([1]));
        let mut signer =
            Signer::<SignerType>::new(1, 1, 1, 1, 0, vec![1], private_key, public_keys, &mut rng)
                .unwrap();
        signer.verify_packet_sigs = false;

        let packet = |msg: Message| Packet {
            version: WIRE_VERSION,
            msg,
            sig: vec![],
        };
        let key_shares = |signer: &Signer<SignerType>| {
            let state = signer.signer.save();
            let shares: Vec<_> = state
                .parties
                .iter()
                .map(|(_, party)| party.private_keys.clone())
                .collect();
            (state.group_key, shares)
        };

        // A new signer has the polynomial it was made with and nothing else.  The check in
        // `process_inbound_messages` allows for that when the signer ignores a packet.
        assert_eq!(signer.dkg_round_leftovers(), ["polynomial"]);
        let ignored = packet(Message::NonceRequest(NonceRequest {
            dkg_id: 1,
            sign_id: 1,
            sign_iter_id: 1,
            message: b"sign".to_vec(),
            signature_type: SignatureType::Frost,
        }));
        let replies = signer.process_inbound_messages(&[ignored], &mut rng);
        assert!(replies.unwrap().is_empty());

        // A first round gives the signer a key, so that the later rounds have one to leave alone
        let rounds = [
            Leave::Completed,
            Leave::LeftOutOfPublicSharesDone,
            Leave::PrivateBeginDigestMismatch,
            Leave::LeftOutOfPrivateSharesDone,
            Leave::SigningRequest,
            Leave::Failed,
            Leave::Completed,
        ];
        for (dkg_id, leave) in (1u64..).zip(rounds) {
            let key_before = key_shares(&signer);
            let key_dkg_id_before = signer.key_dkg_id;
            // the signer's own digest unless this round is to end on a wrong one
            let digest =
                |own: [u8; 32], wrong: Leave| if leave == wrong { [0xff; 32] } else { own };
            // the accepted signers, with this signer left out if the round is to end that way
            let accepted = |left_out: Leave| if leave == left_out { vec![] } else { vec![0] };

            let begin = packet(Message::DkgBegin(DkgBegin {
                dkg_id,
                key_dkg_id: signer.key_dkg_id,
            }));
            let public_shares = signer.process(&begin, &mut rng).unwrap().remove(0);
            let Message::DkgPublicShares(DkgPublicShares { kex_public_key, .. }) = &public_shares
            else {
                panic!("expected DkgPublicShares, got {public_shares:?}");
            };
            let kex_public_key = *kex_public_key;
            // the check below means something: in a round the signer does hold these
            assert!(signer.dkg_round_leftovers().contains(&"polynomial"));
            assert_eq!(signer.kex_private_key * G, kex_public_key);
            signer.process(&packet(public_shares), &mut rng).unwrap();

            let mut end = None;
            'round: {
                let done = Message::DkgPublicSharesDone(DkgPublicSharesDone {
                    dkg_id,
                    signer_ids: accepted(Leave::LeftOutOfPublicSharesDone),
                });
                signer.process(&packet(done), &mut rng).unwrap();
                if leave == Leave::LeftOutOfPublicSharesDone {
                    break 'round;
                }

                let private_begin = Message::DkgPrivateBegin(DkgPrivateBegin {
                    dkg_id,
                    signer_ids: vec![0],
                    key_ids: vec![],
                    public_shares_digest: digest(
                        dkg_public_shares_digest(dkg_id, &signer.dkg_public_shares),
                        Leave::PrivateBeginDigestMismatch,
                    ),
                });
                let mut out = signer.process(&packet(private_begin), &mut rng).unwrap();
                if leave == Leave::PrivateBeginDigestMismatch {
                    assert!(out.is_empty());
                    break 'round;
                }
                signer.process(&packet(out.remove(0)), &mut rng).unwrap();
                assert!(signer.dkg_round_leftovers().contains(&"decrypted_shares"));

                let done = Message::DkgPrivateSharesDone(DkgPrivateSharesDone {
                    dkg_id,
                    signer_ids: accepted(Leave::LeftOutOfPrivateSharesDone),
                });
                signer.process(&packet(done), &mut rng).unwrap();
                if leave == Leave::LeftOutOfPrivateSharesDone {
                    break 'round;
                }

                if leave == Leave::SigningRequest {
                    let request = Message::NonceRequest(NonceRequest {
                        dkg_id: signer.key_dkg_id.unwrap(),
                        sign_id: dkg_id,
                        sign_iter_id: 1,
                        message: b"sign".to_vec(),
                        signature_type: SignatureType::Frost,
                    });
                    let out = signer.process(&packet(request), &mut rng).unwrap();
                    assert!(matches!(out.as_slice(), [Message::NonceResponse(_)]));
                    break 'round;
                }

                let end_begin = Message::DkgEndBegin(DkgEndBegin {
                    dkg_id,
                    signer_ids: vec![0],
                    key_ids: vec![],
                    private_shares_digest: digest(
                        dkg_private_shares_digest(dkg_id, &signer.dkg_private_shares),
                        Leave::Failed,
                    ),
                });
                let out = signer.process(&packet(end_begin), &mut rng).unwrap();
                let [Message::DkgEnd(dkg_end)] = out.as_slice() else {
                    panic!("{leave:?}: expected DkgEnd, got {out:?}");
                };
                end = Some(dkg_end.status.clone());
            }

            let expected_state = if leave == Leave::SigningRequest {
                SignerState::SignGather
            } else {
                SignerState::Idle
            };
            assert_eq!(signer.state, expected_state, "{leave:?}");
            assert_eq!(
                signer.dkg_round_leftovers(),
                Vec::<&str>::new(),
                "{leave:?}"
            );
            assert_ne!(signer.kex_private_key * G, kex_public_key, "{leave:?}");
            // and so does a signer restored from its saved state
            let restored = Signer::<SignerType>::load(&signer.save()).unwrap();
            assert_eq!(
                restored.dkg_round_leftovers(),
                Vec::<&str>::new(),
                "{leave:?}"
            );
            assert!(restored == signer, "{leave:?}");

            if leave == Leave::Completed {
                assert!(matches!(end, Some(DkgStatus::Success)), "{end:?}");
                assert_eq!(signer.key_dkg_id, Some(dkg_id));
                assert_ne!(key_shares(&signer), key_before);
            } else {
                if leave == Leave::Failed {
                    assert!(matches!(end, Some(DkgStatus::Failure(_))), "{end:?}");
                }
                assert_eq!(signer.key_dkg_id, key_dkg_id_before, "{leave:?}");
                assert!(key_shares(&signer) == key_before, "{leave:?}");
            }
        }
        // the last round left it with two keys, and neither has a polynomial
        assert_eq!(signer.held_key_dkg_ids(), [7, 1]);
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn dkg_end_begin_not_for_this_round_is_ignored_v1() {
        dkg_end_begin_not_for_this_round_is_ignored::<v1::Signer>();
    }

    #[test]
    fn dkg_end_begin_not_for_this_round_is_ignored_v2() {
        dkg_end_begin_not_for_this_round_is_ignored::<v2::Signer>();
    }

    /// A signer that is waiting for the `DkgEndBegin` of its round ignores one for an earlier or a
    /// later round, and one that names an unknown signer: it sends nothing, changes nothing and
    /// stays in the round, which then completes with the proper message
    fn dkg_end_begin_not_for_this_round_is_ignored<SignerType: SignerTrait>() {
        let mut rng = OsRng;
        let private_key = Scalar::random(&mut rng);
        let public_key = ecdsa::PublicKey::new(&private_key).unwrap();
        let mut public_keys: PublicKeys = Default::default();
        public_keys.signers.insert(0, public_key);
        public_keys.key_ids.insert(1, public_key);
        public_keys.signer_key_ids.insert(0, HashSet::from([1]));
        let mut signer =
            Signer::<SignerType>::new(1, 1, 1, 1, 0, vec![1], private_key, public_keys, &mut rng)
                .unwrap();
        signer.verify_packet_sigs = false;
        let packet = |msg: Message| Packet {
            version: WIRE_VERSION,
            msg,
            sig: vec![],
        };

        let mut first_end_begin = None;
        for dkg_id in [1u64, 2] {
            let begin = packet(Message::DkgBegin(DkgBegin {
                dkg_id,
                key_dkg_id: signer.key_dkg_id,
            }));
            let public_shares = signer.process(&begin, &mut rng).unwrap().remove(0);
            signer.process(&packet(public_shares), &mut rng).unwrap();
            let done = Message::DkgPublicSharesDone(DkgPublicSharesDone {
                dkg_id,
                signer_ids: vec![0],
            });
            signer.process(&packet(done), &mut rng).unwrap();
            let private_begin = Message::DkgPrivateBegin(DkgPrivateBegin {
                dkg_id,
                signer_ids: vec![0],
                key_ids: vec![],
                public_shares_digest: dkg_public_shares_digest(dkg_id, &signer.dkg_public_shares),
            });
            let private_shares = signer
                .process(&packet(private_begin), &mut rng)
                .unwrap()
                .remove(0);
            signer.process(&packet(private_shares), &mut rng).unwrap();
            let done = Message::DkgPrivateSharesDone(DkgPrivateSharesDone {
                dkg_id,
                signer_ids: vec![0],
            });
            signer.process(&packet(done), &mut rng).unwrap();
            assert_eq!(signer.state, SignerState::DkgPrivateSharesDoneAck);

            let end_begin = DkgEndBegin {
                dkg_id,
                signer_ids: vec![0],
                key_ids: vec![],
                private_shares_digest: dkg_private_shares_digest(
                    dkg_id,
                    &signer.dkg_private_shares,
                ),
            };
            if let Some(old) = &first_end_begin {
                let later = DkgEndBegin {
                    dkg_id: dkg_id + 1,
                    ..end_begin.clone()
                };
                let unknown_signer = DkgEndBegin {
                    signer_ids: vec![0, 7],
                    ..end_begin.clone()
                };
                for ignored in [old, &later, &unknown_signer] {
                    let before = signer.clone();
                    let out = signer
                        .process(&packet(Message::DkgEndBegin(ignored.clone())), &mut rng)
                        .unwrap();
                    assert!(out.is_empty(), "{ignored:?}: {out:?}");
                    assert!(signer == before, "{ignored:?}");
                }
            }
            let out = signer
                .process(&packet(Message::DkgEndBegin(end_begin.clone())), &mut rng)
                .unwrap();
            assert!(
                matches!(out.as_slice(), [Message::DkgEnd(end)] if end.dkg_id == dkg_id && matches!(end.status, DkgStatus::Success)),
                "{out:?}"
            );
            assert_eq!(signer.key_dkg_id, Some(dkg_id));
            assert_eq!(signer.state, SignerState::Idle);
            first_end_begin.get_or_insert(end_begin);
        }
    }
}
