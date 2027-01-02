use crate::{
    common::{check_party_public_shares, PolyCommitment, Signature, SignatureShare},
    compute,
    curve::{
        ecdsa,
        point::{Error as PointError, Point},
        scalar::Scalar,
    },
    errors::{AggregatorError, NonceError},
    net::{
        DkgEnd, DkgPrivateShares, DkgPublicShares, NonceResponse, Packet, SignatureShareResponse,
        SignatureType,
    },
    state_machine::{DkgFailure, OperationResult, PublicKeys, StateMachine},
    taproot::SchnorrProof,
    traits::Aggregator as AggregatorTrait,
};
use core::{cmp::PartialEq, fmt::Debug, num::TryFromIntError};
use hashbrown::{HashMap, HashSet};
use std::{
    collections::BTreeMap,
    fmt,
    time::{Duration, Instant},
};

#[derive(Clone, Default, Debug, PartialEq)]
/// Coordinator states
pub enum State {
    /// The coordinator is idle
    #[default]
    Idle,
    /// The coordinator is asking signers to send public shares
    DkgPublicDistribute,
    /// The coordinator is gathering public shares
    DkgPublicGather,
    /// The coordinator is notifying signers that all public shares are done
    DkgPublicSharesDoneDistribute,
    /// The coordinator is gathering acknowledgments of DkgPublicSharesDone
    DkgPublicSharesDoneGather,
    /// The coordinator is asking signers to send private shares
    DkgPrivateDistribute,
    /// The coordinator is gathering private shares
    DkgPrivateGather,
    /// The coordinator is notifying signers that all private shares are done
    DkgPrivateSharesDoneDistribute,
    /// The coordinator is gathering acknowledgments of DkgPrivateSharesDone
    DkgPrivateSharesDoneGather,
    /// The coordinator is asking signers to compute shares and send end
    DkgEndDistribute,
    /// The coordinator is gathering DKG End messages
    DkgEndGather,
    /// The coordinator is requesting nonces
    NonceRequest(SignatureType),
    /// The coordinator is gathering nonces
    NonceGather(SignatureType),
    /// The coordinator is requesting signature shares
    SigShareRequest(SignatureType),
    /// The coordinator is gathering signature shares
    SigShareGather(SignatureType),
}

impl State {
    /// Whether this is one of the states of a DKG round
    pub fn is_dkg(&self) -> bool {
        !matches!(
            self,
            State::Idle
                | State::NonceRequest(_)
                | State::NonceGather(_)
                | State::SigShareRequest(_)
                | State::SigShareGather(_)
        )
    }
}

#[derive(thiserror::Error, Clone, Debug)]
#[allow(clippy::large_enum_variant)]
/// The error type for the coordinator
#[non_exhaustive]
pub enum Error {
    /// A bad state change was made
    #[error("Bad State Change: {0}")]
    BadStateChange(String),
    /// A bad dkg_id in received message
    #[error("Bad dkg_id: got {0} expected {1}")]
    BadDkgId(u64, u64),
    /// A DKG round was requested with an id not above every round and key already seen
    #[error("DKG round id {0} is not above the highest id seen, {1}")]
    StaleDkgId(u64, u64),
    /// The next DKG round id would overflow
    #[error("DKG round id overflow")]
    DkgIdOverflow,
    /// A bad sign_id in received message
    #[error("Bad sign_id: got {0} expected {1}")]
    BadSignId(u64, u64),
    /// A signing round was requested with a `sign_id` not above the last one used under the key
    #[error("sign_id {0} is not above the last one used under this key, {1}")]
    StaleSignId(u64, u64),
    /// The next `sign_id` or `sign_iter_id` would overflow
    #[error("sign_id or sign_iter_id overflow")]
    SignIdOverflow,
    /// A bad sign_iter_id in received message
    #[error("Bad sign_iter_id: got {0} expected {1}")]
    BadSignIterId(u64, u64),
    /// Signers acknowledged a different set of DKG public shares than the coordinator accepted
    #[error("DKG public shares digest mismatch from signers {0:?}")]
    DkgPublicSharesMismatch(Vec<u32>),
    #[error("DKG public shares from signer {0} were refused as invalid")]
    /// A signer's DKG public shares failed verification, or were for a party the signer doesn't
    /// own or for the same party twice, and were refused at receipt
    DkgPublicSharesInvalid(u32),
    #[error("DKG private shares from signer {0} were refused as invalid")]
    /// A signer's DKG private shares were for a party the signer doesn't own or for the same party
    /// twice, and were refused at receipt
    DkgPrivateSharesInvalid(u32),
    /// Signers acknowledged a different set of DKG private shares than the coordinator accepted
    #[error("DKG private shares digest mismatch from signers {0:?}")]
    DkgPrivateSharesMismatch(Vec<u32>),
    /// SignatureAggregator error
    #[error("Aggregator: {0}")]
    Aggregator(AggregatorError),
    /// No aggregate public key set
    #[error("No aggregate public key set")]
    MissingAggregatePublicKey,
    /// No schnorr proof set
    #[error("No schnorr proof set")]
    MissingSchnorrProof,
    /// No signature set
    #[error("No signature set")]
    MissingSignature,
    /// Missing message response information for a signing round
    #[error("Missing message nonce information")]
    MissingMessageNonceInfo,
    /// Missing public key for signer
    #[error("Missing public key for signer {0}")]
    MissingPublicKeyForSigner(u32),
    /// Missing key IDs for signer
    #[error("Missing key IDs for signer {0}")]
    MissingKeyIDsForSigner(u32),
    /// The signature shares of a signer are not for its own key IDs, or not for its own parties
    /// in the order of its nonces.  The FIRE coordinator marks the signer as malicious.
    #[error("Bad key IDs for signer {0}")]
    BadKeyIDsForSigner(u32),
    /// DKG failure from signers, with a map of signer_id to reported errors and new malicious signer_ids
    #[error("DKG failure from signers")]
    DkgFailure {
        /// failures reported by signers during DkgEnd
        reported_failures: HashMap<u32, DkgFailure>,
        /// signers who were discovered to be malicious during this DKG round
        malicious_signers: HashSet<u32>,
    },
    /// Aggregate key does not match supplied party polynomial
    #[error(
        "Aggregate key and computed key from party polynomials mismatch: got {0}, expected {1}"
    )]
    AggregateKeyPolynomialMismatch(Point, Point),
    /// Supplied party polynomial contained duplicate party IDs
    #[error("Supplied party polynomials contained a duplicate party ID")]
    DuplicatePartyId,
    /// A key was given a participant that is not a configured signer
    #[error("Signer {0} is not in the config")]
    UnknownSigner(u32),
    #[error("Missing coordinator public key")]
    /// Missing coordinator public key"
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
    #[error("No public shares for signer {0}")]
    /// No public shares for the signer who sent private shares
    NoPublicSharesForSigner(u32),
    #[error("A curve point error {0}")]
    /// A curve point error
    Point(#[from] PointError),
    #[error("integer conversion error")]
    /// An error during integer conversion operations
    TryFromInt(#[from] TryFromIntError),
    #[error("Failed to sign a packet: {0}")]
    /// A packet could not be signed with `Config::message_private_key`
    PacketSigning(#[from] ecdsa::Error),
}

impl From<AggregatorError> for Error {
    fn from(err: AggregatorError) -> Self {
        Error::Aggregator(err)
    }
}

impl From<NonceError> for Error {
    fn from(err: NonceError) -> Self {
        Error::Aggregator(err.into())
    }
}

/// Config fields common to all Coordinators
#[derive(Default, Clone, PartialEq)]
pub struct Config {
    /// total number of signers
    pub num_signers: u32,
    /// total number of keys
    pub num_keys: u32,
    /// threshold of keys needed to form a valid signature
    pub threshold: u32,
    /// threshold of keys needed to complete DKG (must be >= threshold)
    pub dkg_threshold: u32,
    /// threshold of keys needed to start a signing round (must be >= threshold)
    pub sign_threshold: u32,
    /// private key used to sign network messages
    pub message_private_key: Scalar,
    /// timeout to gather DkgPublicShares messages
    pub dkg_public_timeout: Option<Duration>,
    /// timeout to gather DkgPrivateShares messages
    pub dkg_private_timeout: Option<Duration>,
    /// timeout to gather DkgEnd messages
    pub dkg_end_timeout: Option<Duration>,
    /// timeout to gather nonces
    pub nonce_timeout: Option<Duration>,
    /// timeout to gather signature shares
    pub sign_timeout: Option<Duration>,
    /// the public keys and key_ids for all signers
    pub public_keys: PublicKeys,
    /// whether to verify the signature on Packets
    pub verify_packet_sigs: bool,
}

impl fmt::Debug for Config {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Config")
            .field("num_signers", &self.num_signers)
            .field("num_keys", &self.num_keys)
            .field("dkg_threshold", &self.dkg_threshold)
            .field("dkg_public_timeout", &self.dkg_public_timeout)
            .field("dkg_private_timeout", &self.dkg_private_timeout)
            .field("dkg_end_timeout", &self.dkg_end_timeout)
            .field("nonce_timeout", &self.nonce_timeout)
            .field("sign_timeout", &self.sign_timeout)
            .field("signer_key_ids", &self.public_keys.signer_key_ids)
            .field("signer_public_keys", &self.public_keys.signers)
            .field("verify_packet_sigs", &self.verify_packet_sigs)
            .finish_non_exhaustive()
    }
}

impl Config {
    /// Create a new config object with no timeouts
    /// dkg_threshold defaults to num_keys
    /// sign_threshold defaults to threshold, and must be >= threshold
    pub fn new(
        num_signers: u32,
        num_keys: u32,
        threshold: u32,
        message_private_key: Scalar,
    ) -> Self {
        Config {
            num_signers,
            num_keys,
            threshold,
            dkg_threshold: num_keys,
            sign_threshold: threshold,
            message_private_key,
            dkg_public_timeout: None,
            dkg_private_timeout: None,
            dkg_end_timeout: None,
            nonce_timeout: None,
            sign_timeout: None,
            public_keys: Default::default(),
            verify_packet_sigs: true,
        }
    }

    #[allow(clippy::too_many_arguments)]
    /// Create a new config object with the passed timeouts
    /// sign_threshold defaults to threshold, and must be >= threshold
    pub fn with_timeouts(
        num_signers: u32,
        num_keys: u32,
        threshold: u32,
        dkg_threshold: u32,
        message_private_key: Scalar,
        dkg_public_timeout: Option<Duration>,
        dkg_private_timeout: Option<Duration>,
        dkg_end_timeout: Option<Duration>,
        nonce_timeout: Option<Duration>,
        sign_timeout: Option<Duration>,
        public_keys: PublicKeys,
    ) -> Self {
        Config {
            num_signers,
            num_keys,
            threshold,
            dkg_threshold,
            sign_threshold: threshold,
            message_private_key,
            dkg_public_timeout,
            dkg_private_timeout,
            dkg_end_timeout,
            nonce_timeout,
            sign_timeout,
            public_keys,
            verify_packet_sigs: true,
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq)]
/// The info for a sign round over specific message bytes
pub struct SignRoundInfo {
    /// the nonce response of a signer id
    pub public_nonces: BTreeMap<u32, NonceResponse>,
    /// which key_ids we've received nonces for this iteration
    pub nonce_recv_key_ids: HashSet<u32>,
    /// which key_ids we're received sig shares for this iteration
    pub sign_recv_key_ids: HashSet<u32>,
    /// which signer_ids we're expecting sig shares from this iteration
    pub sign_wait_signer_ids: HashSet<u32>,
}

/// The group key a coordinator signs under, with everything signing needs from the DKG round that
/// produced it.  It is replaced only, and atomically, when a later DKG round succeeds; starting,
/// failing or abandoning a round never touches it.
#[derive(Clone, Debug, PartialEq)]
pub struct KeyState {
    /// id of the DKG round that produced this key; signing requests carry it
    pub dkg_id: u64,
    /// the aggregate public key
    pub aggregate_public_key: Point,
    /// the polynomial commitments the key was summed over, indexed by party ID
    pub party_polynomials: HashMap<u32, PolyCommitment>,
    /// the signers the key was built over (`DkgEndBegin.signer_ids`); only they may sign under it
    pub signer_ids: HashSet<u32>,
}

impl KeyState {
    /// Build the key made by DKG round `dkg_id` from the commitments of its signers, checking
    /// that every commitment proves knowledge of its constant term in that round, and then
    /// everything `new` checks.
    pub(crate) fn from_dkg_round(
        config: &Config,
        dkg_id: u64,
        party_polynomials: Vec<(u32, PolyCommitment)>,
        signer_ids: HashSet<u32>,
    ) -> Result<Self, Error> {
        let threshold: usize = config.threshold.try_into()?;
        let ctx = dkg_id.to_be_bytes();
        check_commitments(&party_polynomials, |i, comm| {
            check_party_public_shares(i, comm, threshold, &ctx)
        })?;
        let aggregate_public_key = sum_constant_terms(&party_polynomials);
        Self::new(
            config,
            dkg_id,
            aggregate_public_key,
            party_polynomials,
            signer_ids,
        )
    }

    /// Build a key from parts held by the caller, checking that every commitment has `threshold`
    /// terms and names its party, that no party ID repeats, that every signer is configured, and
    /// that the commitments sum to `aggregate_public_key`.
    ///
    /// The commitments' proofs of knowledge are not checked: the DKG round that made the key did
    /// that, and those of a key made before 15.0.0 are not bound to a round.  So a wrong `dkg_id`
    /// is not caught here; signers ignore signing requests for a key they do not hold.
    ///
    /// To give a coordinator a key it did not make itself, put this in [`SavedState::key`].
    pub fn new(
        config: &Config,
        dkg_id: u64,
        aggregate_public_key: Point,
        party_polynomials: Vec<(u32, PolyCommitment)>,
        signer_ids: HashSet<u32>,
    ) -> Result<Self, Error> {
        let threshold: usize = config.threshold.try_into()?;
        check_commitments(&party_polynomials, |i, comm| {
            comm.poly.len() == threshold && comm.id.id == compute::id(i)
        })?;
        let computed_key = sum_constant_terms(&party_polynomials);
        if computed_key != aggregate_public_key {
            return Err(Error::AggregateKeyPolynomialMismatch(
                computed_key,
                aggregate_public_key,
            ));
        }
        let party_polynomials_len = party_polynomials.len();
        let party_polynomials = HashMap::from_iter(party_polynomials);
        if party_polynomials.len() != party_polynomials_len {
            return Err(Error::DuplicatePartyId);
        }
        if let Some(signer_id) = signer_ids
            .iter()
            .find(|id| !config.public_keys.signers.contains_key(*id))
        {
            return Err(Error::UnknownSigner(*signer_id));
        }
        Ok(Self {
            dkg_id,
            aggregate_public_key,
            party_polynomials,
            signer_ids,
        })
    }
}

/// Return `BadPolyCommitments`, naming the parties, if any commitment fails `is_good`
fn check_commitments(
    party_polynomials: &[(u32, PolyCommitment)],
    is_good: impl Fn(u32, &PolyCommitment) -> bool,
) -> Result<(), Error> {
    let bad: Vec<Scalar> = party_polynomials
        .iter()
        .filter(|(i, comm)| !is_good(*i, comm))
        .map(|(i, _)| compute::id(*i))
        .collect();
    if bad.is_empty() {
        Ok(())
    } else {
        Err(Error::Aggregator(AggregatorError::BadPolyCommitments(bad)))
    }
}

/// The aggregate public key of a set of commitments: the sum of their constant terms
fn sum_constant_terms(party_polynomials: &[(u32, PolyCommitment)]) -> Point {
    party_polynomials
        .iter()
        .filter_map(|(_, comm)| comm.poly.first())
        .fold(Point::default(), |s, p| s + p)
}

/// The saved state required to reconstruct a coordinator
#[derive(Default, Clone, Debug, PartialEq)]
pub struct SavedState {
    /// common config fields
    pub config: Config,
    /// current DKG round ID
    pub current_dkg_id: u64,
    /// The last signing round ID used under `key`, or 0 if there was none.  When building a state
    /// by hand, set it to the last `sign_id` that any coordinator used under the key: signers
    /// ignore signing requests that are not above the last one they answered.
    pub current_sign_id: u64,
    /// The last iteration ID used in that signing round.  When building a state by hand, set it
    /// too, or set it to `u64::MAX` if it is not known: with a lower value the coordinator takes
    /// the last signing round's own request, sent again, for a new one.  The next signing round
    /// starts its own iterations.
    pub current_sign_iter_id: u64,
    /// map of DkgPublicShares indexed by signer ID
    pub dkg_public_shares: BTreeMap<u32, DkgPublicShares>,
    /// signers whose DkgPublicSharesDoneAck carried a different public shares digest
    pub dkg_public_shares_mismatched_signer_ids: HashSet<u32>,
    /// digest of the public shares accepted when DkgPublicSharesDone was sent
    pub dkg_public_shares_digest: [u8; 32],
    /// digest of the private shares accepted when DkgPrivateSharesDone was sent
    pub dkg_private_shares_digest: [u8; 32],
    /// signers whose DkgPrivateSharesDoneAck carried a different private shares digest
    pub dkg_private_shares_mismatched_signer_ids: HashSet<u32>,
    /// map of DkgPrivateShares indexed by signer ID
    pub dkg_private_shares: BTreeMap<u32, DkgPrivateShares>,
    /// map of DkgEnd indexed by signer ID
    pub dkg_end_messages: BTreeMap<u32, DkgEnd>,
    /// The key this coordinator signs under, if any.
    ///
    /// To give a coordinator a key it did not make itself, build it with [`KeyState::new`], set
    /// this, `current_sign_id` and `current_sign_iter_id` in the `SavedState` of a new coordinator,
    /// and load that.
    /// Loading does not check the key; [`KeyState::new`] does.
    pub key: Option<KeyState>,
    /// map of SignatureShare indexed by signer ID
    pub signature_shares: BTreeMap<u32, Vec<SignatureShare>>,
    /// map of SignRoundInfo indexed by message bytes
    pub message_nonces: BTreeMap<Vec<u8>, SignRoundInfo>,
    /// current Signature
    pub signature: Option<Signature>,
    /// current SchnorrProof
    pub schnorr_proof: Option<SchnorrProof>,
    /// which signers we're currently waiting on for DKG
    pub dkg_wait_signer_ids: HashSet<u32>,
    /// the bytes that we're signing
    pub message: Vec<u8>,
    /// current state of the state machine
    pub state: State,
    /// start time for NonceRequest
    pub nonce_start: Option<Instant>,
    /// start time for DkgBegin
    pub dkg_public_start: Option<Instant>,
    /// start time for DkgPrivateBegin
    pub dkg_private_start: Option<Instant>,
    /// start time for DkgEndBegin
    pub dkg_end_start: Option<Instant>,
    /// start time for SignatureShareRequest
    pub sign_start: Option<Instant>,
    /// Signers marked as malicious in a signing round, whose nonces the FIRE coordinator ignores.
    ///
    /// A signer is marked if a signing round times out waiting for its signature share, which also
    /// happens to an honest signer that is slow or offline.  It is also marked if its signature
    /// shares are not for its own key IDs and parties.  The coordinator never clears the mark.  To
    /// let a signer sign again, remove it here and load the state.
    ///
    /// A signer whose share does not verify is named in `BadPartySigs` and is not marked.  Signers
    /// make their shares for the signing set of the coordinator whose request they answer.  A
    /// coordinator that follows another's round can have gathered another set, and then the shares
    /// of honest signers don't verify for it, and its timeout can mark signers that were never
    /// asked.  So act on the results of the coordinator that led the round.  An application that
    /// knows this coordinator led it can add the signer named in `BadPartySigs` here itself.
    pub malicious_signer_ids: HashSet<u32>,
    /// set of malicious signers during dkg round
    pub malicious_dkg_signer_ids: HashSet<u32>,
    /// coordinator public key
    pub coordinator_public_key: Option<ecdsa::PublicKey>,
}

/// Coordinator trait for handling the coordination of DKG and sign messages
pub trait Coordinator: Clone + Debug + PartialEq + StateMachine<State, Error> {
    /// Create a new Coordinator
    fn new(config: Config) -> Self;

    /// Load a coordinator from the previously saved `state`
    fn load(state: &SavedState) -> Self;

    /// Save the state required to reconstruct the coordinator
    fn save(&self) -> SavedState;

    /// Retrieve the config
    fn get_config(&self) -> Config;

    /// Set the coordinator public key
    fn set_coordinator_public_key(&mut self, key: Option<ecdsa::PublicKey>);

    /// Process any timeouts, and if none of them fire then process the passed packet
    /// If a timeout does fire, then the coordinator state has changed; this means the
    /// packet is now stale and must be dropped
    fn process(
        &mut self,
        packet: &Packet,
    ) -> Result<(Option<Packet>, Option<OperationResult>), Error>;

    /// Retrieve the aggregate public key
    fn get_aggregate_public_key(&self) -> Option<Point>;

    /// Retrieve the key this coordinator signs under
    fn get_key(&self) -> Option<&KeyState>;

    /// Retrieve the current message bytes being signed
    fn get_message(&self) -> Vec<u8>;

    /// Retrieve the current state
    fn get_state(&self) -> State;

    /// Trigger a DKG round, with an optional `dkg_id`, which must be above the ID of every round
    /// and key this coordinator has seen.
    ///
    /// If the application holds a key this coordinator was not given, give it the key first, as
    /// [`SavedState::key`] describes: the round tells the signers which key the coordinator has.
    fn start_dkg_round(&mut self, dkg_id: Option<u64>) -> Result<Packet, Error>;

    /// Trigger a signing round
    ///
    /// If signers are in a DKG round, the request ends it.
    ///
    /// `sign_id` must be above the last one used under the key, or this returns `StaleSignId`.
    /// Signers ignore a request that is not above the last one they answered, so coordinators
    /// that share a key must share one sequence, and a coordinator that was given its key must be
    /// told where that sequence is; see [`SavedState::current_sign_id`] and
    /// [`SavedState::current_sign_iter_id`].
    ///
    /// Do not use random or hashed ids.  A very high `sign_id` leaves few or none above it, and
    /// the key then can't sign again until an operator lowers both sides:
    /// `Signer::last_sign_round` on the signers, and [`SavedState::current_sign_id`] and
    /// [`SavedState::current_sign_iter_id`] on the coordinators.  A new key starts a new sequence.
    fn start_signing_round(
        &mut self,
        message: &[u8],
        signature_type: SignatureType,
        sign_id: Option<u64>,
    ) -> Result<Packet, Error>;

    /// Abandon any DKG or signing round in progress and return to `Idle`.  The key is kept.
    fn reset(&mut self);
}

/// Why the signers ignore this `DkgPrivateShares`, if they do: it names a party its sender doesn't
/// own, or a party twice.
///
/// A coordinator must refuse every DKG message that the signers ignore.  If it accepts one, it
/// waits for signers to acknowledge a message that none of them has, and the round fails for all
/// of them and not only for the sender.
fn private_shares_refusal<Aggregator: AggregatorTrait>(
    dkg_private_shares: &DkgPrivateShares,
    signer_key_ids: &HashMap<u32, HashSet<u32>>,
) -> Option<&'static str> {
    let mut party_ids = HashSet::new();
    for (party_id, _) in &dkg_private_shares.shares {
        if !Aggregator::signer_owns_party(dkg_private_shares.signer_id, *party_id, signer_key_ids) {
            return Some("signer doesn't own a party it names");
        }
        if !party_ids.insert(*party_id) {
            return Some("names a party twice");
        }
    }
    None
}

/// Whether the shares in a `SignatureShareResponse` are for the parties its signer sent nonces
/// for, in that order.
///
/// The aggregator pairs shares with nonces by position and takes each party's ID from its share.
/// One share under another ID would change what every share is checked against, and the aggregator
/// would name honest parties.  The check uses only the signer's own two messages, so the shares of
/// an honest signer pass it at every coordinator.
fn shares_are_for_nonces<Aggregator: AggregatorTrait>(
    nonce_response: Option<&NonceResponse>,
    sig_share_response: &SignatureShareResponse,
) -> bool {
    let Some(nonce_response) = nonce_response else {
        return false;
    };
    let party_ids = Aggregator::nonce_party_ids(nonce_response.signer_id, &nonce_response.key_ids);
    sig_share_response
        .signature_shares
        .iter()
        .map(|share| share.id)
        .eq(party_ids)
}

/// The coordinator for the FROST algorithm
pub mod frost;

/// The coordinator for the FIRE algorithm
pub mod fire;

#[allow(missing_docs)]
#[cfg(any(test, feature = "testing"))]
pub mod test {
    use hashbrown::{HashMap, HashSet};
    use rand_core::OsRng;
    use std::sync::Once;
    #[cfg(test)]
    use std::time::Duration;
    use tracing_subscriber::{fmt, prelude::*, EnvFilter};

    use crate::{
        common::{PolyCommitment, SignatureShare},
        compute,
        curve::{ecdsa, point::Point, point::G, scalar::Scalar},
        errors::AggregatorError,
        net::{
            DkgBegin, DkgFailure, DkgStatus, Message, NonceRequest, Packet, Signable,
            SignatureShareRequest, SignatureShareResponse, SignatureType, WIRE_VERSION,
        },
        schnorr::{self, ID},
        state_machine::{
            coordinator::{
                Config, Coordinator as CoordinatorTrait, Error, KeyState, SavedState, State,
            },
            signer::{Error as SignerError, Signer, State as SignerState},
            DkgError, Error as StateMachineError, OperationResult, PublicKeys, SignError,
            SignRound, StateMachine,
        },
        traits::Signer as SignerTrait,
        vss::VSS,
    };

    static INIT: Once = Once::new();

    /// The five timeouts have one type, so nothing else notices if two of them are swapped
    #[test]
    fn config_with_timeouts() {
        let [public, private, end, nonce, sign] = [1, 2, 3, 4, 5].map(Duration::from_secs);
        let key = Scalar::random(&mut OsRng);
        let config = Config::with_timeouts(
            10,
            40,
            28,
            36,
            key,
            Some(public),
            Some(private),
            Some(end),
            Some(nonce),
            Some(sign),
            PublicKeys::default(),
        );
        let expected = Config {
            dkg_threshold: 36,
            dkg_public_timeout: Some(public),
            dkg_private_timeout: Some(private),
            dkg_end_timeout: Some(end),
            nonce_timeout: Some(nonce),
            sign_timeout: Some(sign),
            ..Config::new(10, 40, 28, key)
        };
        assert!(config == expected);
    }

    pub fn new_coordinator<Coordinator: CoordinatorTrait>() {
        let mut rng = OsRng;
        let config = Config::new(10, 40, 28, Scalar::random(&mut rng));
        let coordinator = Coordinator::new(config.clone());

        assert_eq!(coordinator.get_config().num_signers, config.num_signers);
        assert_eq!(coordinator.get_config().num_keys, config.num_keys);
        assert_eq!(coordinator.get_config().threshold, config.threshold);
        assert_eq!(
            coordinator.get_config().message_private_key,
            config.message_private_key
        );
        assert_eq!(coordinator.get_state(), State::Idle);
    }

    pub fn coordinator_state_machine<Coordinator: CoordinatorTrait + StateMachine<State, Error>>() {
        let mut rng = OsRng;
        let config = Config::new(3, 3, 3, Scalar::random(&mut rng));
        let mut coordinator = Coordinator::new(config);
        assert!(coordinator.can_move_to(&State::DkgPublicDistribute).is_ok());
        assert!(coordinator.can_move_to(&State::DkgPublicGather).is_err());
        assert!(coordinator
            .can_move_to(&State::DkgPrivateDistribute)
            .is_err());
        assert!(coordinator.can_move_to(&State::DkgPrivateGather).is_err());
        assert!(coordinator.can_move_to(&State::DkgEndDistribute).is_err());
        assert!(coordinator.can_move_to(&State::DkgEndGather).is_err());
        assert!(coordinator.can_move_to(&State::Idle).is_ok());

        coordinator.move_to(State::DkgPublicDistribute).unwrap();
        assert!(coordinator
            .can_move_to(&State::DkgPublicDistribute)
            .is_err());
        assert!(coordinator.can_move_to(&State::DkgPublicGather).is_ok());
        assert!(coordinator
            .can_move_to(&State::DkgPrivateDistribute)
            .is_err());
        assert!(coordinator.can_move_to(&State::DkgPrivateGather).is_err());
        assert!(coordinator.can_move_to(&State::DkgEndDistribute).is_err());
        assert!(coordinator.can_move_to(&State::DkgEndGather).is_err());
        assert!(coordinator.can_move_to(&State::Idle).is_ok());

        coordinator.move_to(State::DkgPublicGather).unwrap();
        assert!(coordinator
            .can_move_to(&State::DkgPublicDistribute)
            .is_err());
        assert!(coordinator.can_move_to(&State::DkgPublicGather).is_ok());
        assert!(coordinator
            .can_move_to(&State::DkgPublicSharesDoneDistribute)
            .is_ok());
        assert!(coordinator
            .can_move_to(&State::DkgPrivateDistribute)
            .is_err());
        assert!(coordinator.can_move_to(&State::DkgPrivateGather).is_err());
        assert!(coordinator.can_move_to(&State::DkgEndDistribute).is_err());
        assert!(coordinator.can_move_to(&State::DkgEndGather).is_err());
        assert!(coordinator.can_move_to(&State::Idle).is_ok());

        coordinator
            .move_to(State::DkgPublicSharesDoneDistribute)
            .unwrap();
        assert!(coordinator
            .can_move_to(&State::DkgPublicSharesDoneGather)
            .is_ok());
        assert!(coordinator
            .can_move_to(&State::DkgPrivateDistribute)
            .is_err());

        coordinator
            .move_to(State::DkgPublicSharesDoneGather)
            .unwrap();
        assert!(coordinator
            .can_move_to(&State::DkgPublicSharesDoneGather)
            .is_ok());
        assert!(coordinator
            .can_move_to(&State::DkgPrivateDistribute)
            .is_ok());

        coordinator.move_to(State::DkgPrivateDistribute).unwrap();
        assert!(coordinator
            .can_move_to(&State::DkgPublicDistribute)
            .is_err());
        assert!(coordinator.can_move_to(&State::DkgPublicGather).is_err());
        assert!(coordinator
            .can_move_to(&State::DkgPrivateDistribute)
            .is_err());
        assert!(coordinator.can_move_to(&State::DkgPrivateGather).is_ok());
        assert!(coordinator.can_move_to(&State::DkgEndDistribute).is_err());
        assert!(coordinator.can_move_to(&State::DkgEndGather).is_err());
        assert!(coordinator.can_move_to(&State::Idle).is_ok());

        coordinator.move_to(State::DkgPrivateGather).unwrap();
        assert!(coordinator
            .can_move_to(&State::DkgPublicDistribute)
            .is_err());
        assert!(coordinator.can_move_to(&State::DkgPublicGather).is_err());
        assert!(coordinator
            .can_move_to(&State::DkgPrivateDistribute)
            .is_err());
        assert!(coordinator.can_move_to(&State::DkgPrivateGather).is_ok());
        assert!(coordinator
            .can_move_to(&State::DkgPrivateSharesDoneDistribute)
            .is_ok());
        assert!(coordinator.can_move_to(&State::DkgEndDistribute).is_err());
        assert!(coordinator.can_move_to(&State::DkgEndGather).is_err());
        assert!(coordinator.can_move_to(&State::Idle).is_ok());

        coordinator
            .move_to(State::DkgPrivateSharesDoneDistribute)
            .unwrap();
        assert!(coordinator
            .can_move_to(&State::DkgPrivateSharesDoneGather)
            .is_ok());
        assert!(coordinator.can_move_to(&State::DkgEndDistribute).is_err());

        coordinator
            .move_to(State::DkgPrivateSharesDoneGather)
            .unwrap();
        assert!(coordinator
            .can_move_to(&State::DkgPrivateSharesDoneGather)
            .is_ok());
        assert!(coordinator.can_move_to(&State::DkgEndDistribute).is_ok());

        coordinator.move_to(State::DkgEndDistribute).unwrap();
        assert!(coordinator.can_move_to(&State::DkgEndGather).is_ok());

        coordinator.move_to(State::DkgEndGather).unwrap();
        assert!(coordinator.can_move_to(&State::Idle).is_ok());
    }

    pub fn start_dkg_round<Coordinator: CoordinatorTrait>(dkg_id: Option<u64>) {
        let mut rng = OsRng;
        let config = Config::new(10, 40, 28, Scalar::random(&mut rng));
        let mut coordinator = Coordinator::new(config);
        let result = coordinator.start_dkg_round(dkg_id);

        assert!(result.is_ok());

        if let Message::DkgBegin(dkg_begin) = result.unwrap().msg {
            if let Some(id) = dkg_id {
                assert_eq!(
                    dkg_begin.dkg_id, id,
                    "Bad dkg_id {} expected {id}",
                    dkg_begin.dkg_id
                );
            } else {
                assert_eq!(
                    dkg_begin.dkg_id, 1,
                    "Bad dkg_id {} expected 1",
                    dkg_begin.dkg_id
                );
            }
        } else {
            panic!("coordinator.start_dkg_round didn't return DkgBegin");
        };

        assert_eq!(coordinator.get_state(), State::DkgPublicGather);
    }

    /// A new coordinator that holds the key `other` holds, given to it and not from a DKG of its own
    fn with_installed_key<Coordinator: CoordinatorTrait>(other: &Coordinator) -> Coordinator {
        restore_key(
            &other.get_config(),
            other.get_key().unwrap().clone(),
            other.save().current_sign_id,
        )
        .unwrap()
    }

    /// A new coordinator given the parts of `key`, and the last `sign_id` used under it, as an
    /// application restoring them from its own storage would do it
    fn restore_key<Coordinator: CoordinatorTrait>(
        config: &Config,
        key: KeyState,
        last_sign_id: u64,
    ) -> Result<Coordinator, Error> {
        let key = KeyState::new(
            config,
            key.dkg_id,
            key.aggregate_public_key,
            key.party_polynomials.into_iter().collect(),
            key.signer_ids,
        )?;
        Ok(Coordinator::load(&SavedState {
            config: config.clone(),
            key: Some(key),
            current_sign_id: last_sign_id,
            // not known
            current_sign_iter_id: u64::MAX,
            ..Default::default()
        }))
    }

    /// A coordinator that is given its key must be able to sign under it, and so must another one
    /// that goes on from where it stopped
    pub fn installed_key_signs<Coordinator: CoordinatorTrait, SignerType: SignerTrait>() {
        let (coordinators, mut signers) = run_dkg::<Coordinator, SignerType>(5, 2);
        let mut coordinator = with_installed_key(&coordinators[0]);

        for signature_type in [
            SignatureType::Frost,
            SignatureType::Schnorr,
            SignatureType::Taproot(None),
        ] {
            for _ in 0..2 {
                let mut next = [with_installed_key(&coordinator)];
                run_sign(&mut next, &mut signers, b"installed", signature_type);
                [coordinator] = next;
            }
        }
    }

    /// The aggregator indexes polynomials up to the threshold, so one of any other length must
    /// be refused when the key is installed, and a short one not found by a panic when it signs
    pub fn installed_polynomials_are_checked<
        Coordinator: CoordinatorTrait,
        SignerType: SignerTrait,
    >() {
        let (coordinators, _) = run_dkg::<Coordinator, SignerType>(5, 2);
        let key = coordinators[0].get_key().unwrap();
        let config = coordinators[0].get_config();

        let threshold = config.threshold as usize;
        for len in [0, 1, threshold - 1, threshold + 1] {
            let mut bad_key = key.clone();
            let (bad_party_id, comm) = bad_key.party_polynomials.iter_mut().next().unwrap();
            let bad_id = compute::id(*bad_party_id);
            comm.poly.resize(len, G);
            let result = restore_key::<Coordinator>(&config, bad_key, 0);
            assert!(
                matches!(&result, Err(Error::Aggregator(AggregatorError::BadPolyCommitments(ids))) if *ids == [bad_id]),
                "{len} coefficients: {result:?}"
            );
        }
    }

    pub fn start_signing_round<Coordinator: CoordinatorTrait>(sign_id: Option<u64>) {
        let mut rng = OsRng;
        let config = Config::new(10, 40, 28, Scalar::random(&mut rng));

        let dkg_id = 1u64;
        let secrets: Vec<Scalar> = (0..28).map(|_| Scalar::random(&mut rng)).collect();
        let poly: Vec<Point> = secrets.iter().map(|a| a * G).collect();
        let id = ID::new(
            &Scalar::from(1),
            &secrets[0],
            &dkg_id.to_be_bytes(),
            &mut rng,
        );
        let key = KeyState::new(
            &config,
            dkg_id,
            poly[0],
            vec![(1, PolyCommitment { id, poly })],
            HashSet::new(),
        )
        .unwrap();
        let mut coordinator: Coordinator = restore_key(&config, key, 0).unwrap();

        let msg = "It was many and many a year ago, in a kingdom by the sea"
            .as_bytes()
            .to_vec();
        let signature_type = SignatureType::Schnorr;
        let result = coordinator.start_signing_round(&msg, signature_type, sign_id);

        assert!(result.is_ok());

        if let Message::NonceRequest(nonce_request) = result.unwrap().msg {
            if let Some(id) = sign_id {
                assert_eq!(
                    nonce_request.sign_id, id,
                    "Bad dkg_id {} expected {id}",
                    nonce_request.sign_id
                );
            } else {
                assert_eq!(
                    nonce_request.sign_id, 1,
                    "Bad dkg_id {} expected 1",
                    nonce_request.sign_id
                );
            }
        } else {
            panic!("coordinator.start_signing_round didn't return NonceRequest");
        };

        assert_eq!(coordinator.get_state(), State::NonceGather(signature_type));
    }

    /// Set up coordinators and signers with packet signature verification off.
    pub fn setup<Coordinator: CoordinatorTrait, SignerType: SignerTrait>(
        num_signers: u32,
        keys_per_signer: u32,
    ) -> (Vec<Coordinator>, Vec<Signer<SignerType>>) {
        setup_with::<Coordinator, SignerType>(num_signers, keys_per_signer, false)
    }

    /// Set up coordinators and signers with packet signature verification on.
    ///
    /// Verification needs a coordinator public key as well, so callers still
    /// have to set that; this only decides the flag at construction time, so
    /// that no mutable accessor is needed afterwards.
    pub fn setup_verifying<Coordinator: CoordinatorTrait, SignerType: SignerTrait>(
        num_signers: u32,
        keys_per_signer: u32,
    ) -> (Vec<Coordinator>, Vec<Signer<SignerType>>) {
        setup_with::<Coordinator, SignerType>(num_signers, keys_per_signer, true)
    }

    fn setup_with<Coordinator: CoordinatorTrait, SignerType: SignerTrait>(
        num_signers: u32,
        keys_per_signer: u32,
        verify_packet_sigs: bool,
    ) -> (Vec<Coordinator>, Vec<Signer<SignerType>>) {
        INIT.call_once(|| {
            tracing_subscriber::registry()
                .with(fmt::layer())
                .with(EnvFilter::from_default_env())
                .init();
        });

        let mut rng = OsRng;
        let num_keys = num_signers * keys_per_signer;
        let threshold = (num_keys * 7) / 10;
        let dkg_threshold = (num_keys * 9) / 10;
        let key_pairs = (0..num_signers)
            .map(|_| {
                let private_key = Scalar::random(&mut rng);
                let public_key = ecdsa::PublicKey::new(&private_key).unwrap();
                (private_key, public_key)
            })
            .collect::<Vec<(Scalar, ecdsa::PublicKey)>>();
        let mut key_id: u32 = 1;
        let mut signer_ids_map = HashMap::new();
        let mut signer_key_ids = HashMap::new();
        let mut signer_key_ids_set = HashMap::new();
        let mut signer_public_keys = HashMap::new();
        let mut key_ids_map = HashMap::new();
        for (i, (private_key, public_key)) in key_pairs.iter().enumerate() {
            let mut key_ids = Vec::new();
            let mut key_ids_set = HashSet::new();
            for _ in 0..keys_per_signer {
                key_ids_map.insert(key_id, *public_key);
                key_ids.push(key_id);
                key_ids_set.insert(key_id);
                key_id += 1;
            }
            signer_ids_map.insert(i as u32, *public_key);
            signer_key_ids.insert(i as u32, key_ids);
            signer_key_ids_set.insert(i as u32, key_ids_set);
            signer_public_keys.insert(i as u32, Point::from(private_key));
        }
        let public_keys = PublicKeys {
            signers: signer_ids_map,
            key_ids: key_ids_map,
            signer_key_ids: signer_key_ids_set.clone(),
        };

        let signers = key_pairs
            .iter()
            .enumerate()
            .map(|(signer_id, (private_key, _public_key))| {
                let mut signer = Signer::<SignerType>::new(
                    threshold,
                    dkg_threshold,
                    num_signers,
                    num_keys,
                    signer_id as u32,
                    signer_key_ids[&(signer_id as u32)].clone(),
                    *private_key,
                    public_keys.clone(),
                    &mut rng,
                )
                .unwrap();
                signer.verify_packet_sigs = verify_packet_sigs;
                signer
            })
            .collect::<Vec<Signer<SignerType>>>();
        let coordinators = key_pairs
            .into_iter()
            .map(|(private_key, _public_key)| {
                Coordinator::new(Config {
                    dkg_threshold,
                    public_keys: public_keys.clone(),
                    verify_packet_sigs,
                    ..Config::new(num_signers, num_keys, threshold, private_key)
                })
            })
            .collect::<Vec<Coordinator>>();
        (coordinators, signers)
    }

    /// Helper function for feeding messages back from the processor into the signing rounds and coordinators
    pub fn feedback_messages<Coordinator: CoordinatorTrait, SignerType: SignerTrait>(
        coordinators: &mut [Coordinator],
        signers: &mut [Signer<SignerType>],
        messages: &[Packet],
    ) -> (Vec<Packet>, Vec<OperationResult>) {
        feedback_mutated_messages(coordinators, signers, messages, |_signer, msgs| msgs)
    }

    /// Helper function for feeding mutated messages back from the processor into the signing rounds and coordinators
    pub fn feedback_mutated_messages<
        Coordinator: CoordinatorTrait,
        SignerType: SignerTrait,
        F: Fn(&Signer<SignerType>, Vec<Packet>) -> Vec<Packet>,
    >(
        coordinators: &mut [Coordinator],
        signers: &mut [Signer<SignerType>],
        messages: &[Packet],
        signer_mutator: F,
    ) -> (Vec<Packet>, Vec<OperationResult>) {
        feedback_mutated_messages_with_errors(coordinators, signers, messages, signer_mutator)
            .unwrap()
    }

    /// Helper function for feeding mutated messages back from the processor into the signing rounds and coordinators
    pub fn feedback_messages_with_errors<Coordinator: CoordinatorTrait, SignerType: SignerTrait>(
        coordinators: &mut [Coordinator],
        signers: &mut [Signer<SignerType>],
        messages: &[Packet],
    ) -> Result<(Vec<Packet>, Vec<OperationResult>), StateMachineError> {
        feedback_mutated_messages_with_errors(coordinators, signers, messages, |_signer, msgs| msgs)
    }

    /// Helper function for feeding mutated messages back from the processor into the signing rounds and coordinators
    pub fn feedback_mutated_messages_with_errors<
        Coordinator: CoordinatorTrait,
        SignerType: SignerTrait,
        F: Fn(&Signer<SignerType>, Vec<Packet>) -> Vec<Packet>,
    >(
        coordinators: &mut [Coordinator],
        signers: &mut [Signer<SignerType>],
        messages: &[Packet],
        signer_mutator: F,
    ) -> Result<(Vec<Packet>, Vec<OperationResult>), StateMachineError> {
        let mut inbound_messages = vec![];
        let mut feedback_messages = vec![];
        let mut rng = OsRng;
        for signer in signers.iter_mut() {
            let outbound_messages = signer.process_inbound_messages(messages, &mut rng)?;
            let outbound_messages = signer_mutator(signer, outbound_messages);
            feedback_messages.extend_from_slice(outbound_messages.as_slice());
            inbound_messages.extend(outbound_messages);
        }
        for signer in signers.iter_mut() {
            let outbound_messages =
                signer.process_inbound_messages(&feedback_messages, &mut rng)?;
            inbound_messages.extend(outbound_messages);
        }
        for coordinator in coordinators.iter_mut() {
            // Process all coordinator messages, but don't bother with propogating these results
            for message in messages {
                let _ = coordinator.process(message)?;
            }
        }
        let mut results = vec![];
        let mut messages = vec![];
        for (i, coordinator) in coordinators.iter_mut().enumerate() {
            for inbound_message in &inbound_messages {
                let (outbound_message, outbound_result) = coordinator.process(inbound_message)?;
                // Only propogate a single coordinator's messages and results
                if i == 0 {
                    messages.extend(outbound_message);
                    results.extend(outbound_result);
                }
            }
        }
        Ok((messages, results))
    }

    /// A re-keying round in which one signer sends a malformed commitment fails, and signing under
    /// the held key goes on, with the signers and coordinators as the round left them.  This is the
    /// path of GHSA-whwx-jj37-4gg5, where that commitment reached `aggregator.init` and panicked.
    ///
    /// It runs on both kinds of coordinator in [`HeldKey`].  The mutator re-proves the kex over the
    /// changed commitments, because otherwise the signers refuse the message for its kex proof and
    /// never look at the commitment.
    pub fn held_key_survives_a_malformed_rekey<
        Coordinator: CoordinatorTrait,
        SignerType: SignerTrait,
    >(
        held: HeldKey,
    ) {
        let fixture = held_key_fixture::<Coordinator, SignerType>(4, 2, held);
        let mut coordinators = fixture.coordinators;
        let mut signers = fixture.signers;

        // Round two, in which signer 0 empties the polynomial inside each of its commitments
        // and re-proves the kex so the message is otherwise well formed.
        let begin = coordinators[0].start_dkg_round(None).unwrap();
        let (outbound, _) = feedback_mutated_messages(
            &mut coordinators,
            &mut signers,
            &[begin],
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
                        let mut rng = OsRng;
                        let kex_private_key = Scalar::random(&mut rng);
                        shares.kex_public_key = kex_private_key * G;
                        shares.kex_proof = crate::net::DkgPublicShares::kex_prove(
                            shares.dkg_id,
                            shares.signer_id,
                            &shares.comms,
                            &kex_private_key,
                            &mut rng,
                        );
                        Packet {
                            version: WIRE_VERSION,
                            sig: packet.sig.clone(),
                            msg: Message::DkgPublicShares(shares),
                        }
                    })
                    .collect()
            },
        );

        // Drive the failed round to quiescence.
        let mut pending = outbound;
        for _ in 0..12 {
            if pending.is_empty() {
                break;
            }
            let (next, _) = feedback_messages(&mut coordinators, &mut signers, &pending);
            pending = next;
        }

        assert_eq!(
            coordinators[0].get_aggregate_public_key(),
            Some(fixture.key),
            "a failed re-keying must leave the held key alone"
        );
        run_sign(
            &mut coordinators,
            &mut signers,
            b"held key",
            SignatureType::Frost,
        );
    }

    /// How a coordinator came to be holding a group key.
    ///
    /// These are not interchangeable, and the difference is the one that hid
    /// GHSA-whwx-jj37-4gg5 from three reviewers in a row. Until #267 a coordinator that ran the
    /// round still held that round's `dkg_private_shares`, so a *second* round on the same object
    /// stalled at `DkgPrivateGather` and never reached the state where the advisory's panic was
    /// reachable. A coordinator restored with a key, having run no DKG of its own, did reach it.
    /// Every per-round-state test is expected to run on both.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum HeldKey {
        /// The coordinator ran the DKG round that produced the key.
        RanTheRound,
        /// The coordinator was constructed and handed the key, as one restored from storage and
        /// then asked to re-key would be.
        RestoredWithKey,
    }

    /// A coordinator and signers holding a group key, reached either way.
    pub struct HeldKeyFixture<Coordinator: CoordinatorTrait, SignerType: SignerTrait> {
        /// coordinators holding the key
        pub coordinators: Vec<Coordinator>,
        /// signers holding their shares of it
        pub signers: Vec<Signer<SignerType>>,
        /// the aggregate public key they hold
        pub key: Point,
    }

    /// Build a [`HeldKeyFixture`] in the requested configuration.
    pub fn held_key_fixture<Coordinator: CoordinatorTrait, SignerType: SignerTrait>(
        num_signers: u32,
        keys_per_signer: u32,
        held: HeldKey,
    ) -> HeldKeyFixture<Coordinator, SignerType> {
        let (coordinators, signers) =
            run_dkg::<Coordinator, SignerType>(num_signers, keys_per_signer);
        let key = coordinators[0]
            .get_aggregate_public_key()
            .expect("run_dkg must leave a key");

        let coordinators = match held {
            HeldKey::RanTheRound => coordinators,
            HeldKey::RestoredWithKey => coordinators.iter().map(with_installed_key).collect(),
        };

        HeldKeyFixture {
            coordinators,
            signers,
            key,
        }
    }

    pub fn run_dkg<Coordinator: CoordinatorTrait, SignerType: SignerTrait>(
        num_signers: u32,
        keys_per_signer: u32,
    ) -> (Vec<Coordinator>, Vec<Signer<SignerType>>) {
        let (mut coordinators, mut signers) =
            setup::<Coordinator, SignerType>(num_signers, keys_per_signer);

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
            matches!(&outbound_messages[0].msg, Message::DkgPrivateBegin(_)),
            "Expected DkgPrivateBegin message"
        );

        // persist the state machines before continuing
        let new_coordinators = coordinators
            .iter()
            .map(|c| Coordinator::load(&c.save()))
            .collect::<Vec<Coordinator>>();

        assert_eq!(coordinators, new_coordinators);

        coordinators = new_coordinators;

        let new_signers = signers
            .iter()
            .map(|s| Signer::<SignerType>::load(&s.save()).unwrap())
            .collect::<Vec<Signer<SignerType>>>();

        assert_eq!(signers, new_signers);

        signers = new_signers;

        // Send the DKG Private Begin message to all signers and share their responses with the coordinator and signers
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
        assert_eq!(operation_results.len(), 0);
        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(outbound_messages[0].msg, Message::DkgPrivateSharesDone(_)),
            "Expected DkgPrivateSharesDone message"
        );

        // Send DkgPrivateSharesDone to signers and collect their acks back to the coordinator
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
        assert_eq!(operation_results.len(), 0);
        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(outbound_messages[0].msg, Message::DkgEndBegin(_)),
            "Expected DkgEndBegin message"
        );

        // persist the state machines before continuing
        let new_coordinators = coordinators
            .iter()
            .map(|c| Coordinator::load(&c.save()))
            .collect::<Vec<Coordinator>>();

        assert_eq!(coordinators, new_coordinators);

        coordinators = new_coordinators;

        let new_signers = signers
            .iter()
            .map(|s| Signer::<SignerType>::load(&s.save()).unwrap())
            .collect::<Vec<Signer<SignerType>>>();

        assert_eq!(signers, new_signers);

        signers = new_signers;

        // Send the DkgEndBegin message to all signers and share their responses with the coordinator and signers
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
        assert_eq!(outbound_messages.len(), 0);
        assert_eq!(operation_results.len(), 1);
        let OperationResult::Dkg(point) = operation_results[0] else {
            panic!("Expected Dkg Operation result");
        };
        assert_ne!(point, Point::default());
        for coordinator in coordinators.iter() {
            assert_eq!(coordinator.get_aggregate_public_key(), Some(point));
            assert_eq!(coordinator.get_state(), State::Idle);
        }

        // persist the state machines before continuing
        let new_coordinators = coordinators
            .iter()
            .map(|c| Coordinator::load(&c.save()))
            .collect::<Vec<Coordinator>>();

        assert_eq!(coordinators, new_coordinators);

        coordinators = new_coordinators;

        let new_signers = signers
            .iter()
            .map(|s| Signer::<SignerType>::load(&s.save()).unwrap())
            .collect::<Vec<Signer<SignerType>>>();

        assert_eq!(signers, new_signers);

        signers = new_signers;

        (coordinators, signers)
    }

    pub fn run_sign<Coordinator: CoordinatorTrait, SignerType: SignerTrait>(
        coordinators: &mut [Coordinator],
        signers: &mut Vec<Signer<SignerType>>,
        msg: &[u8],
        signature_type: SignatureType,
    ) -> OperationResult {
        // Start a signing round
        let message = coordinators
            .first_mut()
            .unwrap()
            .start_signing_round(msg, signature_type, None)
            .unwrap();
        assert_eq!(
            coordinators.first_mut().unwrap().get_state(),
            State::NonceGather(signature_type)
        );

        // Send the message to all signers and gather responses by sharing with all other signers and coordinator
        let (outbound_messages, operation_results) =
            feedback_messages(coordinators, signers, &[message]);
        assert!(operation_results.is_empty());
        assert_eq!(
            coordinators.first_mut().unwrap().get_state(),
            State::SigShareGather(signature_type)
        );

        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(outbound_messages[0].msg, Message::SignatureShareRequest(_)),
            "Expected SignatureShareRequest message"
        );

        // persist the coordinators before continuing
        let _new_coordinators = coordinators
            .iter()
            .map(|c| Coordinator::load(&c.save()))
            .collect::<Vec<Coordinator>>();

        let new_signers = signers
            .iter()
            .map(|s| Signer::<SignerType>::load(&s.save()).unwrap())
            .collect::<Vec<Signer<SignerType>>>();

        assert_eq!(signers, &new_signers);

        // Send the SignatureShareRequest message to all signers and share their responses with the coordinator and signers
        let (outbound_messages, operation_results) =
            feedback_messages(coordinators, signers, &outbound_messages);
        assert!(outbound_messages.is_empty());
        assert_eq!(operation_results.len(), 1);
        match &operation_results[0] {
            OperationResult::Sign(sig) => {
                let SignatureType::Frost = signature_type else {
                    panic!("Expected OperationResult::Sign");
                };
                for coordinator in coordinators.iter() {
                    assert!(sig.verify(
                        &coordinator
                            .get_aggregate_public_key()
                            .expect("No aggregate public key set!"),
                        msg
                    ));
                    assert_eq!(coordinator.get_state(), State::Idle);
                }
            }
            OperationResult::SignSchnorr(sig) => {
                let SignatureType::Schnorr = signature_type else {
                    panic!("Expected OperationResult::SignSchnorr");
                };
                for coordinator in coordinators.iter() {
                    assert!(sig.verify(
                        &coordinator
                            .get_aggregate_public_key()
                            .expect("No aggregate public key set!")
                            .x(),
                        msg
                    ));
                    assert_eq!(coordinator.get_state(), State::Idle);
                }
            }
            OperationResult::SignTaproot(sig) => {
                let SignatureType::Taproot(merkle_root) = signature_type else {
                    panic!("Expected OperationResult::SignTaproot");
                };
                for coordinator in coordinators.iter() {
                    let tweaked_public_key = compute::tweaked_public_key(
                        &coordinator
                            .get_aggregate_public_key()
                            .expect("No aggregate public key set!"),
                        merkle_root,
                    );

                    assert!(sig.verify(&tweaked_public_key.x(), msg));
                    assert_eq!(coordinator.get_state(), State::Idle);
                }
            }
            _ => panic!("Expected OperationResult"),
        }

        operation_results[0].clone()
    }

    pub fn run_dkg_sign<Coordinator: CoordinatorTrait, SignerType: SignerTrait>(
        num_signers: u32,
        keys_per_signer: u32,
    ) {
        let (mut coordinators, mut signers) =
            run_dkg::<Coordinator, SignerType>(num_signers, keys_per_signer);

        let msg = "It was many and many a year ago, in a kingdom by the sea"
            .as_bytes()
            .to_vec();

        run_sign::<Coordinator, SignerType>(
            &mut coordinators,
            &mut signers,
            &msg,
            SignatureType::Frost,
        );
        run_sign::<Coordinator, SignerType>(
            &mut coordinators,
            &mut signers,
            &msg,
            SignatureType::Schnorr,
        );
        run_sign::<Coordinator, SignerType>(
            &mut coordinators,
            &mut signers,
            &msg,
            SignatureType::Taproot(None),
        );
        run_sign::<Coordinator, SignerType>(
            &mut coordinators,
            &mut signers,
            &msg,
            SignatureType::Taproot(Some([128u8; 32])),
        );
    }

    /// The same coordinators and signers must be able to run DKG again, both after a round that
    /// completed and after one that was abandoned part way, and sign under each new key.
    pub fn repeated_dkg<Coordinator: CoordinatorTrait, SignerType: SignerTrait>() {
        let (mut coordinators, mut signers) = run_dkg::<Coordinator, SignerType>(5, 2);
        let mut key = coordinators[0].get_aggregate_public_key().unwrap();

        for abandon_first in [false, false, true] {
            if abandon_first {
                // Stop once the coordinators hold every private share, then give up on the round
                let mut pending = vec![coordinators[0].start_dkg_round(None).unwrap()];
                for _ in 0..3 {
                    (pending, _) = feedback_messages(&mut coordinators, &mut signers, &pending);
                }
                assert!(matches!(pending[0].msg, Message::DkgPrivateSharesDone(_)));
                for coordinator in coordinators.iter_mut() {
                    coordinator.reset();
                }
            }

            let mut pending = vec![coordinators[0].start_dkg_round(None).unwrap()];
            let mut results = vec![];
            while !pending.is_empty() {
                let (outbound, round_results) =
                    feedback_messages(&mut coordinators, &mut signers, &pending);
                results.extend(round_results);
                pending = outbound;
            }
            let [OperationResult::Dkg(new_key)] = results.as_slice() else {
                panic!(
                    "DKG must complete again, got {results:?} in state {:?}",
                    coordinators[0].get_state()
                );
            };
            assert_ne!(*new_key, key);
            key = *new_key;

            for signature_type in [SignatureType::Frost, SignatureType::Taproot(None)] {
                run_sign(&mut coordinators, &mut signers, b"new key", signature_type);
            }
        }
    }

    pub fn verify_packet_sigs<Coordinator: CoordinatorTrait, SignerType: SignerTrait>() {
        verify_removed_coordinator_key_on_signers::<Coordinator, SignerType>();
        verify_removed_coordinator_key_on_coordinator::<Coordinator, SignerType>();
        verify_changed_coordinator_key_on_signers::<Coordinator, SignerType>();
        verify_changed_coordinator_key_on_coordinator::<Coordinator, SignerType>();
    }

    /// A message key that can't sign is an error, not a panic
    pub fn bad_message_private_key<Coordinator: CoordinatorTrait>() {
        let config = Config::new(5, 10, 7, Scalar::from(0));
        let result = Coordinator::new(config).start_dkg_round(None);
        assert!(matches!(result, Err(Error::PacketSigning(_))), "{result:?}");
    }

    /// A packet from another version is refused with its own error, before anything changes,
    /// whether or not signatures are checked
    pub fn another_version_is_refused<Coordinator: CoordinatorTrait, SignerType: SignerTrait>() {
        let mut rng = OsRng;
        for verify in [false, true] {
            let (mut coordinators, mut signers) = if verify {
                setup_verifying::<Coordinator, SignerType>(5, 1)
            } else {
                setup::<Coordinator, SignerType>(5, 1)
            };
            let packet = coordinators[0].start_dkg_round(None).unwrap();
            let coordinator = &mut coordinators[1];
            let signer = &mut signers[0];

            // No coordinator public key is set yet, so with `verify` anything that got past the
            // version would be `MissingCoordinatorPublicKey`
            for version in [0, WIRE_VERSION - 1, WIRE_VERSION + 1, u32::MAX] {
                let packet = Packet {
                    version,
                    ..packet.clone()
                };

                let before = coordinator.clone();
                let result = coordinator.process(&packet);
                assert!(
                    matches!(result, Err(Error::PacketVersion { received, expected: WIRE_VERSION }) if received == version),
                    "{result:?}"
                );
                assert_eq!(*coordinator, before);

                let before = signer.clone();
                let result = signer.process(&packet, &mut rng);
                assert!(
                    matches!(result, Err(SignerError::PacketVersion { received, expected: WIRE_VERSION }) if received == version),
                    "{result:?}"
                );
                assert_eq!(*signer, before);
            }

            // The same packet with the right version starts the round
            let public_key = coordinator.get_config().public_keys.signers[&0];
            coordinator.set_coordinator_public_key(Some(public_key));
            signer.coordinator_public_key = Some(public_key);
            coordinator.process(&packet).unwrap();
            assert_eq!(coordinator.get_state(), State::DkgPublicGather);
            assert!(!signer.process(&packet, &mut rng).unwrap().is_empty());
        }
    }

    pub fn verify_removed_coordinator_key_on_signers<
        Coordinator: CoordinatorTrait,
        SignerType: SignerTrait,
    >() {
        let (coordinators, mut signers) = setup_verifying::<Coordinator, SignerType>(5, 1);
        let mut coordinators = vec![coordinators[0].clone()];

        for coordinator in coordinators.iter_mut() {
            let coordinator_public_key = coordinator.get_config().public_keys.signers[&0];
            coordinator.set_coordinator_public_key(Some(coordinator_public_key));
        }

        for signer in signers.iter_mut() {
            let coordinator_public_key = signer.public_keys.signers[&0];
            signer.coordinator_public_key = Some(coordinator_public_key);
        }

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
        match &outbound_messages[0].msg {
            Message::DkgPrivateBegin(_) => {}
            _ => {
                panic!("Expected DkgPrivateBegin message");
            }
        }

        // Send the DKG Private Begin message to all signers and share their responses with the coordinator and signers
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
        assert_eq!(operation_results.len(), 0);
        assert_eq!(outbound_messages.len(), 1);
        match &outbound_messages[0].msg {
            Message::DkgPrivateSharesDone(_) => {}
            _ => {
                panic!("Expected DkgPrivateSharesDone message");
            }
        }

        // Send DkgPrivateSharesDone to signers and collect their acks back to the coordinator
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
        assert_eq!(operation_results.len(), 0);
        assert_eq!(outbound_messages.len(), 1);
        match &outbound_messages[0].msg {
            Message::DkgEndBegin(_) => {}
            _ => {
                panic!("Expected DkgEndBegin message");
            }
        }

        // Send the DkgEndBegin message to all signers and share their responses with the coordinator and signers
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
        assert_eq!(outbound_messages.len(), 0);
        assert_eq!(operation_results.len(), 1);
        match operation_results[0] {
            OperationResult::Dkg(point) => {
                assert_ne!(point, Point::default());
                for coordinator in coordinators.iter() {
                    assert_eq!(coordinator.get_aggregate_public_key(), Some(point));
                    assert_eq!(coordinator.get_state(), State::Idle);
                }
            }
            _ => panic!("Expected Dkg Operation result"),
        }

        let msg = "It was many and many a year ago, in a kingdom by the sea"
            .as_bytes()
            .to_vec();

        run_sign::<Coordinator, SignerType>(
            &mut coordinators,
            &mut signers,
            &msg,
            SignatureType::Frost,
        );

        // Remove the coordinator public key on the signers and show that signers fail to verify
        for signer in signers.iter_mut() {
            signer.coordinator_public_key = None;
        }

        let message = coordinators
            .first_mut()
            .unwrap()
            .start_dkg_round(None)
            .unwrap();
        assert_eq!(
            coordinators.first_mut().unwrap().get_state(),
            State::DkgPublicGather
        );

        let result = feedback_messages_with_errors(&mut coordinators, &mut signers, &[message]);
        assert!(matches!(
            result,
            Err(StateMachineError::Signer(
                SignerError::MissingCoordinatorPublicKey
            ))
        ));
    }

    // Remove the coordinator public key on the coordinator and show that signatures fail to verify
    pub fn verify_removed_coordinator_key_on_coordinator<
        Coordinator: CoordinatorTrait,
        SignerType: SignerTrait,
    >() {
        let (coordinators, mut signers) = setup_verifying::<Coordinator, SignerType>(5, 1);
        let mut coordinators = vec![coordinators[0].clone()];

        for coordinator in coordinators.iter_mut() {
            coordinator.set_coordinator_public_key(None);
        }

        for signer in signers.iter_mut() {
            let coordinator_public_key = signer.public_keys.signers[&0];
            signer.coordinator_public_key = Some(coordinator_public_key);
        }

        let message = coordinators
            .first_mut()
            .unwrap()
            .start_dkg_round(None)
            .unwrap();
        assert_eq!(
            coordinators.first_mut().unwrap().get_state(),
            State::DkgPublicGather
        );

        let result = feedback_messages_with_errors(&mut coordinators, &mut signers, &[message]);
        assert!(matches!(
            result,
            Err(StateMachineError::Coordinator(
                Error::MissingCoordinatorPublicKey
            ))
        ));
    }

    // Change the coordinator public key on the signers and show that signatures fail to verify
    pub fn verify_changed_coordinator_key_on_signers<
        Coordinator: CoordinatorTrait,
        SignerType: SignerTrait,
    >() {
        let (coordinators, mut signers) = setup_verifying::<Coordinator, SignerType>(5, 1);
        let mut coordinators = vec![coordinators[0].clone()];

        for coordinator in coordinators.iter_mut() {
            let coordinator_public_key = coordinator.get_config().public_keys.signers[&0];
            coordinator.set_coordinator_public_key(Some(coordinator_public_key));
        }

        for signer in signers.iter_mut() {
            let coordinator_public_key = signer.public_keys.signers[&1];
            signer.coordinator_public_key = Some(coordinator_public_key);
        }

        let message = coordinators
            .first_mut()
            .unwrap()
            .start_dkg_round(None)
            .unwrap();
        assert_eq!(
            coordinators.first_mut().unwrap().get_state(),
            State::DkgPublicGather
        );

        let result = feedback_messages_with_errors(&mut coordinators, &mut signers, &[message]);
        assert!(matches!(
            result,
            Err(StateMachineError::Signer(
                SignerError::InvalidPacketSignature
            ))
        ));
    }

    // Change the coordinator public key on the coordinator and show that signatures fail to verify
    pub fn verify_changed_coordinator_key_on_coordinator<
        Coordinator: CoordinatorTrait,
        SignerType: SignerTrait,
    >() {
        let (coordinators, mut signers) = setup_verifying::<Coordinator, SignerType>(5, 1);
        let mut coordinators = vec![coordinators[0].clone()];

        for coordinator in coordinators.iter_mut() {
            let coordinator_public_key = coordinator.get_config().public_keys.signers[&1];
            coordinator.set_coordinator_public_key(Some(coordinator_public_key));
        }

        for signer in signers.iter_mut() {
            let coordinator_public_key = signer.public_keys.signers[&0];
            signer.coordinator_public_key = Some(coordinator_public_key);
        }

        let message = coordinators
            .first_mut()
            .unwrap()
            .start_dkg_round(None)
            .unwrap();
        assert_eq!(
            coordinators.first_mut().unwrap().get_state(),
            State::DkgPublicGather
        );

        let result = feedback_messages_with_errors(&mut coordinators, &mut signers, &[message]);
        assert!(matches!(
            result,
            Err(StateMachineError::Coordinator(
                Error::InvalidPacketSignature
            ))
        ));
    }

    /// Run DKG then sign a message, but alter the signature shares for signer 0.  This should trigger the aggregator internal check_signature_shares function to run and determine which parties signatures were bad.
    /// Because of the differences between how parties are represented in v1 and v2, we need to pass in a vector of the expected bad parties.
    pub fn check_signature_shares<Coordinator: CoordinatorTrait, SignerType: SignerTrait>(
        num_signers: u32,
        keys_per_signer: u32,
        signature_type: SignatureType,
        bad_parties: Vec<u32>,
    ) {
        let (mut coordinators, mut signers) =
            run_dkg::<Coordinator, SignerType>(num_signers, keys_per_signer);

        let msg = "It was many and many a year ago, in a kingdom by the sea"
            .as_bytes()
            .to_vec();
        // Start a signing round
        let message = coordinators
            .first_mut()
            .unwrap()
            .start_signing_round(&msg, signature_type, None)
            .unwrap();
        assert_eq!(
            coordinators.first_mut().unwrap().get_state(),
            State::NonceGather(signature_type)
        );

        // Send the message to all signers and gather responses by sharing with all other signers and coordinator
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &[message]);
        assert!(operation_results.is_empty());
        assert_eq!(
            coordinators.first_mut().unwrap().get_state(),
            State::SigShareGather(signature_type)
        );

        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(outbound_messages[0].msg, Message::SignatureShareRequest(_)),
            "Expected SignatureShareRequest message"
        );

        // Send the SignatureShareRequest message to all signers and share their responses with the coordinator and signers
        let (outbound_messages, operation_results) = feedback_mutated_messages(
            &mut coordinators,
            &mut signers,
            &outbound_messages,
            |signer, packets| {
                if signer.signer_id != 0 {
                    return packets.clone();
                }
                packets
                    .iter()
                    .map(|packet| {
                        let Message::SignatureShareResponse(response) = &packet.msg else {
                            return packet.clone();
                        };
                        // mutate one of the shares
                        let sshares: Vec<SignatureShare> = response
                            .signature_shares
                            .iter()
                            .map(|share| SignatureShare {
                                id: share.id,
                                key_ids: share.key_ids.clone(),
                                z_i: share.z_i + Scalar::from(1),
                            })
                            .collect();
                        Packet {
                            version: WIRE_VERSION,
                            msg: Message::SignatureShareResponse(SignatureShareResponse {
                                dkg_id: response.dkg_id,
                                sign_id: response.sign_id,
                                sign_iter_id: response.sign_iter_id,
                                signer_id: response.signer_id,
                                signature_shares: sshares,
                            }),
                            sig: vec![],
                        }
                    })
                    .collect()
            },
        );
        assert!(outbound_messages.is_empty());
        assert_eq!(operation_results.len(), 1);
        let OperationResult::SignError(SignError::Coordinator(Error::Aggregator(
            AggregatorError::BadPartySigs(parties),
        ))) = &operation_results[0]
        else {
            panic!("Expected OperationResult::SignError(SignError::Coordinator(Error::Aggregator(AggregatorError::BadPartySigs(parties))))");
        };
        assert_eq!(
            parties, &bad_parties,
            "Expected BadPartySigs from {bad_parties:?}, got {:?}",
            operation_results[0]
        );
    }

    pub fn equal_after_save_load<Coordinator: CoordinatorTrait, SignerType: SignerTrait>(
        num_signers: u32,
        keys_per_signer: u32,
    ) {
        let (coordinators, signers) =
            setup::<Coordinator, SignerType>(num_signers, keys_per_signer);

        let loaded_coordinators = coordinators
            .iter()
            .map(|c| Coordinator::load(&c.save()))
            .collect::<Vec<Coordinator>>();

        assert_eq!(coordinators, loaded_coordinators);

        let loaded_signers = signers
            .iter()
            .map(|s| Signer::<SignerType>::load(&s.save()).unwrap())
            .collect::<Vec<Signer<SignerType>>>();

        assert_eq!(signers, loaded_signers);
    }

    /// Test if a signer will generate a new nonce after a signing round as a defense
    /// against a malicious coordinator who requests multiple signing rounds
    /// with no nonce round in between to generate a new nonce
    pub fn gen_nonces<Coordinator: CoordinatorTrait, SignerType: SignerTrait>(
        num_signers: u32,
        keys_per_signer: u32,
    ) {
        let mut rng = OsRng;

        let (mut coordinators, mut signers) =
            run_dkg::<Coordinator, SignerType>(num_signers, keys_per_signer);

        let msg = "It was many and many a year ago, in a kingdom by the sea"
            .as_bytes()
            .to_vec();

        let signature_type = SignatureType::Frost;

        // Start a signing round
        let message = coordinators
            .first_mut()
            .unwrap()
            .start_signing_round(&msg, signature_type, None)
            .unwrap();
        assert_eq!(
            coordinators.first_mut().unwrap().get_state(),
            State::NonceGather(signature_type)
        );

        // Send the NonceRequest to all signers and gather NonceResponses
        // by sharing with all other signers and coordinator
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &[message]);
        assert!(operation_results.is_empty());
        assert_eq!(
            coordinators.first_mut().unwrap().get_state(),
            State::SigShareGather(signature_type)
        );

        // Once the coordinator has received sufficient NonceResponses,
        // it should send out a SignatureShareRequest
        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(outbound_messages[0].msg, Message::SignatureShareRequest(_)),
            "Expected SignatureShareRequest message"
        );

        // Pass the SignatureShareRequest to the first signer and get his SignatureShares
        // which should use the nonce generated before sending out NonceResponse above
        let messages1 = signers[0].process(&outbound_messages[0], &mut rng).unwrap();

        // Pass the SignatureShareRequest to the second signer and get his SignatureShares
        // which should use the nonce generated just before sending out the previous SignatureShare
        let messages2 = signers[0].process(&outbound_messages[0], &mut rng).unwrap();

        // iterate through the responses and collect the embedded shares
        // if the signer didn't generate a nonce after sending the first signature shares
        // then the shares should be the same, since the message and everything else is
        for (message1, message2) in messages1.into_iter().zip(messages2) {
            let share1 = if let Message::SignatureShareResponse(response) = message1 {
                response.signature_shares[0].clone()
            } else {
                panic!("Message should have been SignatureShareResponse");
            };
            let share2 = if let Message::SignatureShareResponse(response) = message2 {
                response.signature_shares[0].clone()
            } else {
                panic!("Message should have been SignatureShareResponse");
            };

            assert_ne!(share1.z_i, share2.z_i);
        }
    }

    pub fn bad_signature_share_request<Coordinator: CoordinatorTrait, SignerType: SignerTrait>(
        num_signers: u32,
        keys_per_signer: u32,
    ) {
        let (mut coordinators, mut signers) =
            run_dkg::<Coordinator, SignerType>(num_signers, keys_per_signer);

        let msg = "It was many and many a year ago, in a kingdom by the sea"
            .as_bytes()
            .to_vec();

        // Start a signing round
        let signature_type = SignatureType::Frost;
        let message = coordinators
            .first_mut()
            .unwrap()
            .start_signing_round(&msg, signature_type, None)
            .unwrap();
        assert_eq!(
            coordinators.first_mut().unwrap().get_state(),
            State::NonceGather(signature_type)
        );

        // Send the message to all signers and gather responses by sharing with all other signers and coordinator
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &[message]);
        assert!(operation_results.is_empty());
        assert_eq!(
            coordinators.first_mut().unwrap().get_state(),
            State::SigShareGather(signature_type)
        );

        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(outbound_messages[0].msg, Message::SignatureShareRequest(_)),
            "Expected SignatureShareRequest message"
        );

        // test request with no NonceResponses — signers are in SignGather, errors before state change
        let mut packet = outbound_messages[0].clone();
        let Message::SignatureShareRequest(ref mut request) = packet.msg else {
            panic!("failed to match message");
        };
        request.nonce_responses.clear();

        // Send the SignatureShareRequest message to all signers and share
        // their responses with the coordinator and signers
        let result = feedback_messages_with_errors(&mut coordinators, &mut signers, &[packet]);
        assert!(
            matches!(
                result,
                Err(StateMachineError::Signer(SignerError::InvalidNonceResponse))
            ),
            "Should have received signer invalid nonce response error, got {result:?}"
        );

        // test request with a duplicate NonceResponse
        let mut packet = outbound_messages[0].clone();
        let Message::SignatureShareRequest(ref mut request) = packet.msg else {
            panic!("failed to match message");
        };
        request
            .nonce_responses
            .push(request.nonce_responses[0].clone());

        // Send the SignatureShareRequest message to all signers and share
        // their responses with the coordinator and signers
        let result = feedback_messages_with_errors(&mut coordinators, &mut signers, &[packet]);
        assert!(
            matches!(
                result,
                Err(StateMachineError::Signer(SignerError::InvalidNonceResponse))
            ),
            "Should have received signer invalid nonce response error, got {result:?}"
        );

        // test request with an out of range signer_id
        let mut packet = outbound_messages[0].clone();
        let Message::SignatureShareRequest(ref mut request) = packet.msg else {
            panic!("failed to match message");
        };
        request.nonce_responses[0].signer_id = num_signers;

        // Send the SignatureShareRequest message to all signers and share
        // their responses with the coordinator and signers
        let result = feedback_messages_with_errors(&mut coordinators, &mut signers, &[packet]);
        assert!(
            matches!(
                result,
                Err(StateMachineError::Signer(SignerError::InvalidNonceResponse))
            ),
            "Should have received signer invalid nonce response error, got {result:?}"
        );

        // send valid SSR last — signers are still in SignGather after all error cases
        let messages = outbound_messages.clone();
        let result = feedback_messages_with_errors(&mut coordinators, &mut signers, &messages);
        assert!(result.is_ok());
    }

    pub fn invalid_nonce<Coordinator: CoordinatorTrait, SignerType: SignerTrait>(
        num_signers: u32,
        keys_per_signer: u32,
    ) {
        let (mut coordinators, mut signers) =
            run_dkg::<Coordinator, SignerType>(num_signers, keys_per_signer);

        let msg = "It was many and many a year ago, in a kingdom by the sea"
            .as_bytes()
            .to_vec();

        // Start a signing round
        let signature_type = SignatureType::Frost;
        let message = coordinators
            .first_mut()
            .unwrap()
            .start_signing_round(&msg, signature_type, None)
            .unwrap();
        assert_eq!(
            coordinators.first_mut().unwrap().get_state(),
            State::NonceGather(signature_type)
        );

        // Send the message to all signers and gather responses by sharing with all other signers and coordinator
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &[message]);
        assert!(operation_results.is_empty());
        assert_eq!(
            coordinators.first_mut().unwrap().get_state(),
            State::SigShareGather(signature_type)
        );

        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(outbound_messages[0].msg, Message::SignatureShareRequest(_)),
            "Expected SignatureShareRequest message"
        );

        // test request with NonceResponse having zero nonce — signers are in SignGather, errors before state change
        let mut packet = outbound_messages[0].clone();
        let Message::SignatureShareRequest(ref mut request) = packet.msg else {
            panic!("failed to match message");
        };
        for nonce_response in &mut request.nonce_responses {
            for nonce in &mut nonce_response.nonces {
                nonce.D = Point::new();
                nonce.E = Point::new();
            }
        }

        // Send the SignatureShareRequest message to all signers and share
        // their responses with the coordinator and signers
        let result = feedback_messages_with_errors(&mut coordinators, &mut signers, &[packet]);
        assert!(
            matches!(
                result,
                Err(StateMachineError::Signer(SignerError::InvalidNonceResponse))
            ),
            "Should have received signer invalid nonce response error, got {result:?}"
        );

        // test request with NonceResponse having generator nonce
        let mut packet = outbound_messages[0].clone();
        let Message::SignatureShareRequest(ref mut request) = packet.msg else {
            panic!("failed to match message");
        };
        for nonce_response in &mut request.nonce_responses {
            for nonce in &mut nonce_response.nonces {
                nonce.D = G;
                nonce.E = G;
            }
        }

        // Send the SignatureShareRequest message to all signers and share
        // their responses with the coordinator and signers
        let result = feedback_messages_with_errors(&mut coordinators, &mut signers, &[packet]);
        assert!(
            matches!(
                result,
                Err(StateMachineError::Signer(SignerError::InvalidNonceResponse))
            ),
            "Should have received signer invalid nonce response error, got {result:?}"
        );

        // test request with a duplicate NonceResponse
        let mut packet = outbound_messages[0].clone();
        let Message::SignatureShareRequest(ref mut request) = packet.msg else {
            panic!("failed to match message");
        };
        request
            .nonce_responses
            .push(request.nonce_responses[0].clone());

        // Send the SignatureShareRequest message to all signers and share
        // their responses with the coordinator and signers
        let result = feedback_messages_with_errors(&mut coordinators, &mut signers, &[packet]);
        assert!(
            matches!(
                result,
                Err(StateMachineError::Signer(SignerError::InvalidNonceResponse))
            ),
            "Should have received signer invalid nonce response error, got {result:?}"
        );

        // test request with an out of range signer_id
        let mut packet = outbound_messages[0].clone();
        let Message::SignatureShareRequest(ref mut request) = packet.msg else {
            panic!("failed to match message");
        };
        request.nonce_responses[0].signer_id = num_signers;

        // Send the SignatureShareRequest message to all signers and share
        // their responses with the coordinator and signers
        let result = feedback_messages_with_errors(&mut coordinators, &mut signers, &[packet]);
        assert!(
            matches!(
                result,
                Err(StateMachineError::Signer(SignerError::InvalidNonceResponse))
            ),
            "Should have received signer invalid nonce response error, got {result:?}"
        );

        // send valid SSR last — signers are still in SignGather after all error cases
        let messages = outbound_messages.clone();
        let result = feedback_messages_with_errors(&mut coordinators, &mut signers, &messages);
        assert!(result.is_ok());
    }

    /// A signer can't replace another signer's commitment at the coordinator.
    ///
    /// Signer 1 sends its honest DkgPublicShares to the signers, and to the coordinator a version
    /// with one more commitment, for a party of signer 0.  The proof of knowledge in it is valid
    /// for that party.  The signers would refuse such a message, so the coordinator must too.
    /// Otherwise it computes a group key that is not the key the signers hold.
    ///
    /// Returns the coordinator and the results it reported.
    pub fn commitment_for_another_signers_party<
        Coordinator: CoordinatorTrait,
        SignerType: SignerTrait,
    >() -> (Coordinator, Vec<OperationResult>) {
        let (mut coordinators, mut signers) = setup::<Coordinator, SignerType>(5, 2);
        let mut coordinator = coordinators.remove(0);
        let mut rng = OsRng;

        let begin = coordinator.start_dkg_round(None).unwrap();
        let mut packets = vec![];
        for signer in signers.iter_mut() {
            packets.extend(
                signer
                    .process_inbound_messages(std::slice::from_ref(&begin), &mut rng)
                    .unwrap(),
            );
        }

        let mut results = vec![];
        let mut victim_party = None;
        for packet in &packets {
            let mut packet = packet.clone();
            let Message::DkgPublicShares(ref mut shares) = packet.msg else {
                panic!("expected DkgPublicShares, got {:?}", packet.msg);
            };
            if shares.signer_id == 0 {
                victim_party = Some(shares.comms[0].0);
            } else if shares.signer_id == 1 {
                let party_id = victim_party.expect("signer 0 answers first");
                let threshold = coordinator.get_config().threshold;
                let poly = VSS::random_poly(threshold - 1, &mut rng);
                let comm = PolyCommitment {
                    id: ID::new(
                        &compute::id(party_id),
                        &poly.data()[0],
                        &shares.dkg_id.to_be_bytes(),
                        &mut rng,
                    ),
                    poly: poly.data().iter().map(|a| a * G).collect(),
                };
                assert!(crate::common::check_public_shares(
                    &comm,
                    threshold as usize,
                    &shares.dkg_id.to_be_bytes()
                ));
                shares.comms.push((party_id, comm));
            }
            let (outbound, result) = coordinator.process(&packet).unwrap();
            assert!(outbound.is_none());
            results.extend(result);
        }

        // The message is refused whole
        assert!(!coordinator.save().dkg_public_shares.contains_key(&1));
        (coordinator, results)
    }

    pub fn empty_public_shares<Coordinator: CoordinatorTrait, SignerType: SignerTrait>(
        num_signers: u32,
        keys_per_signer: u32,
    ) {
        let (mut coordinators, mut signers) =
            setup::<Coordinator, SignerType>(num_signers, keys_per_signer);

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
        let (outbound_messages, operation_results) = feedback_mutated_messages(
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
                        let public_shares = crate::net::DkgPublicShares {
                            dkg_id: shares.dkg_id,
                            signer_id: shares.signer_id,
                            comms: vec![],
                            kex_public_key: Point::new(),
                            kex_proof: schnorr::Proof {
                                R: Point::new(),
                                s: Scalar::new(),
                            },
                        };
                        Packet {
                            version: WIRE_VERSION,
                            msg: Message::DkgPublicShares(public_shares),
                            sig: vec![],
                        }
                    })
                    .collect()
            },
        );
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
        assert_eq!(operation_results.len(), 0);
        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(outbound_messages[0].msg, Message::DkgPrivateSharesDone(_)),
            "Expected DkgPrivateSharesDone message"
        );

        // Send DkgPrivateSharesDone to signers and collect their acks back to the coordinator
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
        assert_eq!(operation_results.len(), 0);
        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(outbound_messages[0].msg, Message::DkgEndBegin(_)),
            "Expected DkgEndBegin message"
        );

        // Send the DkgEndBegin message to all signers and share their responses with the coordinator and signers
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
        assert_eq!(outbound_messages.len(), 0);
        assert_eq!(operation_results.len(), 1);
        let OperationResult::DkgError(DkgError::DkgEndFailure {
            reported_failures, ..
        }) = &operation_results[0]
        else {
            panic!(
                "Expected OperationResult::DkgError got {:?}",
                operation_results[0]
            );
        };
        assert_eq!(
            reported_failures.len(),
            num_signers as usize,
            "Expected {num_signers} DkgFailures got {}",
            reported_failures.len()
        );
        let expected_signer_ids = (0..1).collect::<HashSet<u32>>();
        for dkg_failure in reported_failures {
            let (_, DkgFailure::MissingPublicShares(signer_ids)) = dkg_failure else {
                panic!("Expected DkgFailure::MissingPublicShares got {dkg_failure:?}");
            };
            assert_eq!(
                expected_signer_ids, *signer_ids,
                "Expected signer_ids {expected_signer_ids:?} got {signer_ids:?}"
            );
        }
    }

    /// Run DKG with signer 1 presenting signer 0's constant terms and proofs of knowledge as its
    /// own, under higher coefficients of its choice.  Everything else about its message is valid,
    /// including the key exchange proof, which covers the commitments.
    pub fn run_dkg_with_copied_proof<Coordinator: CoordinatorTrait, SignerType: SignerTrait>(
    ) -> (Coordinator, Vec<OperationResult>) {
        let (mut coordinators, mut signers) = setup::<Coordinator, SignerType>(5, 2);
        coordinators.truncate(1);

        // Signer 0 goes first, as it would when someone copies from it
        let copied = std::cell::RefCell::new(vec![]);
        let mut pending = vec![coordinators[0].start_dkg_round(None).unwrap()];
        let mut results = vec![];
        while !pending.is_empty() {
            let (outbound, round_results) = feedback_mutated_messages(
                &mut coordinators,
                &mut signers,
                &pending,
                |signer, mut packets| {
                    for packet in packets.iter_mut() {
                        let Message::DkgPublicShares(ref mut shares) = packet.msg else {
                            continue;
                        };
                        if signer.signer_id == 0 {
                            *copied.borrow_mut() = shares.comms.clone();
                        } else if signer.signer_id == 1 {
                            for ((_, own), (_, other)) in
                                shares.comms.iter_mut().zip(copied.borrow().iter())
                            {
                                own.id = other.id.clone();
                                own.poly[0] = other.poly[0];
                            }
                            let kex_private_key = Scalar::random(&mut OsRng);
                            shares.kex_public_key = kex_private_key * G;
                            shares.kex_proof = crate::net::DkgPublicShares::kex_prove(
                                shares.dkg_id,
                                shares.signer_id,
                                &shares.comms,
                                &kex_private_key,
                                &mut OsRng,
                            );
                        }
                    }
                    packets
                },
            );
            results.extend(round_results);
            pending = outbound;
        }
        assert!(!copied.borrow().is_empty());
        (coordinators.remove(0), results)
    }

    /// A `DkgPublicShares` message that names a party twice is refused whole.
    ///
    /// A party has one polynomial commitment.  Signer 1 repeats the entry for its first party,
    /// and the coordinator must not store the message.
    ///
    /// Returns the coordinator and the results it reported.
    pub fn public_shares_naming_a_party_twice<
        Coordinator: CoordinatorTrait,
        SignerType: SignerTrait,
    >() -> (Coordinator, Vec<OperationResult>) {
        let (mut coordinators, mut signers) = setup::<Coordinator, SignerType>(5, 2);
        let mut coordinator = coordinators.remove(0);
        let mut rng = OsRng;
        let mut results = vec![];

        let begin = coordinator.start_dkg_round(None).unwrap();
        for signer in signers.iter_mut() {
            let packets = signer
                .process_inbound_messages(std::slice::from_ref(&begin), &mut rng)
                .unwrap();
            assert_eq!(packets.len(), 1);
            let mut packet = packets[0].clone();
            let Message::DkgPublicShares(ref mut shares) = packet.msg else {
                panic!("expected DkgPublicShares, got {:?}", packet.msg);
            };
            if shares.signer_id == 1 {
                let repeated = shares.comms[0].clone();
                shares.comms.push(repeated);
            }
            let (outbound, result) = coordinator.process(&packet).unwrap();
            assert!(outbound.is_none());
            results.extend(result);
        }

        assert!(!coordinator.save().dkg_public_shares.contains_key(&1));
        (coordinator, results)
    }

    pub fn empty_private_shares<Coordinator: CoordinatorTrait, SignerType: SignerTrait>(
        num_signers: u32,
        keys_per_signer: u32,
    ) {
        let (mut coordinators, mut signers) =
            setup::<Coordinator, SignerType>(num_signers, keys_per_signer);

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

        // Send the DKG Begin message to all signers and gather responses by sharing with all other signers and coordinator
        let (outbound_messages, operation_results) = feedback_mutated_messages(
            &mut coordinators,
            &mut signers,
            &[outbound_messages[0].clone()],
            |signer, packets| {
                if signer.signer_id != 0 {
                    return packets.clone();
                }
                packets
                    .iter()
                    .map(|packet| {
                        let Message::DkgPrivateShares(shares) = &packet.msg else {
                            return packet.clone();
                        };
                        let private_shares = crate::net::DkgPrivateShares {
                            dkg_id: shares.dkg_id,
                            signer_id: shares.signer_id,
                            shares: vec![],
                        };
                        Packet {
                            version: WIRE_VERSION,
                            msg: Message::DkgPrivateShares(private_shares),
                            sig: vec![],
                        }
                    })
                    .collect()
            },
        );
        assert_eq!(operation_results.len(), 0);
        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(&outbound_messages[0].msg, Message::DkgPrivateSharesDone(_)),
            "Expected DkgPrivateSharesDone message"
        );

        // Send DkgPrivateSharesDone to signers and collect their acks back to the coordinator
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
        assert_eq!(operation_results.len(), 0);
        assert_eq!(outbound_messages.len(), 1);
        assert!(
            matches!(&outbound_messages[0].msg, Message::DkgEndBegin(_)),
            "Expected DkgEndBegin message"
        );

        // Send the DkgEndBegin message to all signers and share their responses with the coordinator and signers
        let (outbound_messages, operation_results) =
            feedback_messages(&mut coordinators, &mut signers, &outbound_messages);
        assert_eq!(outbound_messages.len(), 0);
        assert_eq!(operation_results.len(), 1);
        let OperationResult::DkgError(DkgError::DkgEndFailure {
            reported_failures, ..
        }) = &operation_results[0]
        else {
            panic!(
                "Expected OperationResult::DkgError(DkgError::DkgEndFailure) got {:?}",
                operation_results[0]
            );
        };
        assert_eq!(
            reported_failures.len(),
            num_signers as usize,
            "Expected {num_signers} DkgFailures got {}",
            reported_failures.len()
        );
        let expected_signer_ids = (0..1).collect::<HashSet<u32>>();
        for dkg_failure in reported_failures {
            let (_, DkgFailure::MissingPrivateShares(signer_ids)) = dkg_failure else {
                panic!("Expected DkgFailure::MissingPublicShares got {dkg_failure:?}");
            };
            assert_eq!(
                expected_signer_ids, *signer_ids,
                "Expected signer_ids {expected_signer_ids:?} got {signer_ids:?}"
            );
        }
    }

    #[cfg(any(test, feature = "testing-btc"))]
    use crate::btc::UnsignedTx;

    #[cfg(any(test, feature = "testing-btc"))]
    use bitcoin::{
        blockdata::script::Builder,
        opcodes::all::*,
        secp256k1::{Secp256k1, XOnlyPublicKey},
        taproot::{self, LeafVersion, TaprootBuilder},
        TapSighashType, Witness,
    };

    /// Create a taproot transaction with key and script spends, then sign/verify each spend path
    #[cfg(any(test, feature = "testing-btc"))]
    pub fn btc_sign_verify<Coordinator: CoordinatorTrait, SignerType: SignerTrait>(
        num_signers: u32,
        keys_per_signer: u32,
    ) {
        let (mut coordinators, mut signers) =
            run_dkg::<Coordinator, SignerType>(num_signers, keys_per_signer);

        let aggregate_public_key = coordinators[0]
            .get_aggregate_public_key()
            .expect("public key");
        let aggregate_xonly_key = XOnlyPublicKey::from_slice(&aggregate_public_key.x().to_bytes())
            .expect("failed to create XOnlyPublicKey");

        let secp = Secp256k1::new();
        let script = Builder::new()
            .push_x_only_key(&aggregate_xonly_key)
            .push_opcode(OP_CHECKSIG)
            .into_script();
        let spend_info = TaprootBuilder::new()
            .add_leaf(0, script.clone())
            .unwrap()
            .finalize(&secp, aggregate_xonly_key)
            .expect("failed to finalize taproot_spend_info");
        let merkle_root = spend_info.merkle_root();
        let internal_key = spend_info.internal_key();
        let unsigned = UnsignedTx::new(internal_key);

        // test the key spend
        let sighash = unsigned
            .compute_sighash(&secp, merkle_root)
            .expect("failed to compute taproot sighash");
        let msg: &[u8] = sighash.as_ref();

        let raw_merkle_root = merkle_root.map(|root| {
            let bytes: [u8; 32] = *root.to_raw_hash().as_ref();
            bytes
        });

        let OperationResult::SignTaproot(proof) = run_sign::<Coordinator, SignerType>(
            &mut coordinators,
            &mut signers,
            msg,
            SignatureType::Taproot(raw_merkle_root),
        ) else {
            panic!("taproot signature failed");
        };

        let schnorr_sig = bitcoin::secp256k1::schnorr::Signature::from_slice(&proof.to_bytes())
            .expect("Failed to parse Signature from slice");
        let taproot_sig = taproot::Signature {
            signature: schnorr_sig,
            sighash_type: TapSighashType::All,
        };

        unsigned
            .verify_signature(&secp, &taproot_sig, merkle_root)
            .expect("signature verification failed");

        // test the script spend
        let sighash = unsigned
            .compute_script_sighash(&secp, merkle_root, &script)
            .expect("failed to compute taproot sighash");
        let msg: &[u8] = sighash.as_ref();

        let OperationResult::SignSchnorr(proof) = run_sign::<Coordinator, SignerType>(
            &mut coordinators,
            &mut signers,
            msg,
            SignatureType::Schnorr,
        ) else {
            panic!("schnorr signature failed");
        };

        let schnorr_sig = bitcoin::secp256k1::schnorr::Signature::from_slice(&proof.to_bytes())
            .expect("Failed to parse Signature from slice");
        let taproot_sig = taproot::Signature {
            signature: schnorr_sig,
            sighash_type: TapSighashType::All,
        };

        let control_block = spend_info
            .control_block(&(script.clone(), LeafVersion::TapScript))
            .expect("insert the accept script into the control block");

        println!("ControlBlock {control_block:?}");

        let mut witness = Witness::new();
        witness.push(taproot_sig.to_vec());
        witness.push(script.as_bytes());
        witness.push(control_block.serialize());

        unsigned
            .verify_witness(&secp, witness, merkle_root)
            .expect("signature verification failed");
    }

    /// A signer that sends one valid `DkgPublicShares` to the coordinator and most signers, and a
    /// different valid one to `victim`, must make the round abort before any private shares are
    /// sent, naming the signer whose view disagrees with the coordinator's.
    pub fn equivocating_public_shares<Coordinator: CoordinatorTrait, SignerType: SignerTrait>(
        num_signers: u32,
        keys_per_signer: u32,
    ) {
        let (mut coordinators, mut signers) =
            setup::<Coordinator, SignerType>(num_signers, keys_per_signer);
        let mut rng = OsRng;
        let equivocator = 0usize;
        let victim = 1usize;

        let dkg_begin = coordinators[0].start_dkg_round(None).unwrap();

        // A second instance of the equivocating signer produces a different, independently valid
        // set of public shares for the same round.
        let mut equivocator_twin = signers[equivocator].clone();
        let alternate = equivocator_twin
            .process_inbound_messages(std::slice::from_ref(&dkg_begin), &mut rng)
            .unwrap();
        assert_eq!(alternate.len(), 1);

        let mut public_shares = vec![];
        for signer in signers.iter_mut() {
            public_shares.extend(
                signer
                    .process_inbound_messages(std::slice::from_ref(&dkg_begin), &mut rng)
                    .unwrap(),
            );
        }
        assert_eq!(public_shares.len(), signers.len());
        assert_ne!(public_shares[equivocator].msg, alternate[0].msg);

        // Everyone but the victim sees the equivocator's first message; the victim sees the second.
        for (i, signer) in signers.iter_mut().enumerate() {
            let inbound: Vec<Packet> = public_shares
                .iter()
                .enumerate()
                .map(|(j, packet)| {
                    if i == victim && j == equivocator {
                        alternate[0].clone()
                    } else {
                        packet.clone()
                    }
                })
                .collect();
            let outbound = signer.process_inbound_messages(&inbound, &mut rng).unwrap();
            assert!(outbound.is_empty());
        }

        let mut done = None;
        for packet in &public_shares {
            let (outbound, result) = coordinators[0].process(packet).unwrap();
            assert!(result.is_none());
            if outbound.is_some() {
                done = outbound;
            }
        }
        let done = done.expect("coordinator should send DkgPublicSharesDone");
        assert!(matches!(done.msg, Message::DkgPublicSharesDone(_)));

        let mut acks = vec![];
        for signer in signers.iter_mut() {
            acks.extend(
                signer
                    .process_inbound_messages(std::slice::from_ref(&done), &mut rng)
                    .unwrap(),
            );
        }
        assert_eq!(acks.len(), signers.len());

        let mut results = vec![];
        for ack in &acks {
            let (outbound, result) = coordinators[0].process(ack).unwrap();
            assert!(outbound.is_none(), "no DkgPrivateBegin may be sent");
            results.extend(result);
        }
        assert_eq!(results.len(), 1);
        let OperationResult::DkgError(DkgError::DkgPublicSharesMismatch(signer_ids)) = &results[0]
        else {
            panic!(
                "Expected DkgError::DkgPublicSharesMismatch, got {:?}",
                results[0]
            );
        };
        assert_eq!(signer_ids, &vec![signers[victim].signer_id]);
        assert_eq!(coordinators[0].get_state(), State::Idle);
    }

    /// A signer that sends one valid `DkgPublicShares` to the coordinator and a different valid
    /// one to every signer must make the round abort before any private shares are sent.
    ///
    /// This is the other shape of `equivocating_public_shares`.  There one signer's view differs
    /// from the coordinator's.  Here the coordinator's view differs from every honest signer's.
    /// The equivocator acknowledges what it sent the coordinator, so its own digest matches, and
    /// the mismatch names every honest signer: it says whose view differs from the coordinator's,
    /// not who sent two messages.
    pub fn equivocating_public_shares_to_coordinator<
        Coordinator: CoordinatorTrait,
        SignerType: SignerTrait,
    >(
        num_signers: u32,
        keys_per_signer: u32,
    ) {
        let (mut coordinators, mut signers) =
            setup::<Coordinator, SignerType>(num_signers, keys_per_signer);
        let mut rng = OsRng;
        let equivocator = 0usize;

        let dkg_begin = coordinators[0].start_dkg_round(None).unwrap();

        // A second instance of the equivocating signer produces a different, independently valid
        // set of public shares for the same round.  It stands for what the equivocator tells the
        // coordinator.
        let mut equivocator_twin = signers[equivocator].clone();
        let alternate = equivocator_twin
            .process_inbound_messages(std::slice::from_ref(&dkg_begin), &mut rng)
            .unwrap();
        assert_eq!(alternate.len(), 1);

        let mut public_shares = vec![];
        for signer in signers.iter_mut() {
            public_shares.extend(
                signer
                    .process_inbound_messages(std::slice::from_ref(&dkg_begin), &mut rng)
                    .unwrap(),
            );
        }
        assert_eq!(public_shares.len(), signers.len());
        assert_ne!(public_shares[equivocator].msg, alternate[0].msg);

        // Every signer sees the equivocator's first message
        for signer in signers.iter_mut() {
            let outbound = signer
                .process_inbound_messages(&public_shares, &mut rng)
                .unwrap();
            assert!(outbound.is_empty());
        }

        // The coordinator sees the second, and so does the equivocator's twin
        let coordinator_view: Vec<Packet> = public_shares
            .iter()
            .enumerate()
            .map(|(j, packet)| {
                if j == equivocator {
                    alternate[0].clone()
                } else {
                    packet.clone()
                }
            })
            .collect();
        let outbound = equivocator_twin
            .process_inbound_messages(&coordinator_view, &mut rng)
            .unwrap();
        assert!(outbound.is_empty());

        let mut done = None;
        for packet in &coordinator_view {
            let (outbound, result) = coordinators[0].process(packet).unwrap();
            assert!(result.is_none());
            if outbound.is_some() {
                done = outbound;
            }
        }
        let done = done.expect("coordinator should send DkgPublicSharesDone");
        assert!(matches!(done.msg, Message::DkgPublicSharesDone(_)));

        // The honest signers acknowledge what they saw, the equivocator what it sent the
        // coordinator
        let mut acks = vec![];
        for (i, signer) in signers.iter_mut().enumerate() {
            let signer = if i == equivocator {
                &mut equivocator_twin
            } else {
                signer
            };
            acks.extend(
                signer
                    .process_inbound_messages(std::slice::from_ref(&done), &mut rng)
                    .unwrap(),
            );
        }
        assert_eq!(acks.len(), signers.len());

        let mut results = vec![];
        for ack in &acks {
            let (outbound, result) = coordinators[0].process(ack).unwrap();
            assert!(outbound.is_none(), "no DkgPrivateBegin may be sent");
            results.extend(result);
        }
        assert_eq!(results.len(), 1);
        let OperationResult::DkgError(DkgError::DkgPublicSharesMismatch(signer_ids)) = &results[0]
        else {
            panic!(
                "Expected DkgError::DkgPublicSharesMismatch, got {:?}",
                results[0]
            );
        };
        let mut honest: Vec<u32> = signers
            .iter()
            .enumerate()
            .filter(|(i, _)| *i != equivocator)
            .map(|(_, signer)| signer.signer_id)
            .collect();
        honest.sort_unstable();
        assert_eq!(signer_ids, &honest);
        assert_eq!(coordinators[0].get_state(), State::Idle);
    }

    /// Signers must not send private shares when the coordinator's `DkgPrivateBegin` echoes a
    /// public shares digest that differs from their own, e.g. a coordinator that skipped the ack
    /// comparison or is equivocating.
    pub fn private_begin_digest_mismatch<Coordinator: CoordinatorTrait, SignerType: SignerTrait>(
        num_signers: u32,
        keys_per_signer: u32,
    ) {
        let (mut coordinators, mut signers) =
            setup::<Coordinator, SignerType>(num_signers, keys_per_signer);
        let mut rng = OsRng;

        let dkg_begin = coordinators[0].start_dkg_round(None).unwrap();
        let (outbound, _) = feedback_messages(&mut coordinators, &mut signers, &[dkg_begin]);
        let (outbound, results) = feedback_messages(&mut coordinators, &mut signers, &outbound);
        assert!(results.is_empty());
        assert_eq!(outbound.len(), 1);

        let mut private_begin = outbound[0].clone();
        let Message::DkgPrivateBegin(ref mut msg) = private_begin.msg else {
            panic!("Expected DkgPrivateBegin, got {:?}", private_begin.msg);
        };
        msg.public_shares_digest[0] ^= 1;

        for signer in signers.iter_mut() {
            let outbound = signer
                .process_inbound_messages(std::slice::from_ref(&private_begin), &mut rng)
                .unwrap();
            assert!(
                outbound.is_empty(),
                "signer {} sent {:?} despite a digest mismatch",
                signer.signer_id,
                outbound
            );
            assert_eq!(signer.state, SignerState::Idle);
        }
    }

    /// A signer that sends one `DkgPrivateShares` to the coordinator and most signers, and to
    /// `victim` a copy in which the ciphertext for one of the victim's own keys is corrupted (the
    /// private-shares scenario of #190, under an unchanged key exchange key), must make the round
    /// abort before `DkgEndBegin`, naming the signer whose view disagrees with the coordinator's.
    pub fn equivocating_private_shares<Coordinator: CoordinatorTrait, SignerType: SignerTrait>(
        num_signers: u32,
        keys_per_signer: u32,
    ) {
        let (mut coordinators, mut signers) =
            setup::<Coordinator, SignerType>(num_signers, keys_per_signer);
        let mut rng = OsRng;
        let equivocator = 0usize;
        let victim = 1usize;

        // Run the public phase normally, up to the coordinator's DkgPrivateBegin.
        let dkg_begin = coordinators[0].start_dkg_round(None).unwrap();
        let (outbound, _) = feedback_messages(&mut coordinators, &mut signers, &[dkg_begin]);
        let (outbound, results) = feedback_messages(&mut coordinators, &mut signers, &outbound);
        assert!(results.is_empty());
        assert_eq!(outbound.len(), 1);
        let private_begin = outbound[0].clone();
        assert!(matches!(private_begin.msg, Message::DkgPrivateBegin(_)));

        let mut private_shares = vec![];
        for signer in signers.iter_mut() {
            private_shares.extend(
                signer
                    .process_inbound_messages(std::slice::from_ref(&private_begin), &mut rng)
                    .unwrap(),
            );
        }
        assert_eq!(private_shares.len(), signers.len());

        let victim_key_id = signers[victim].signer.get_key_ids()[0];
        let mut alternate = private_shares[equivocator].clone();
        let Message::DkgPrivateShares(ref mut msg) = alternate.msg else {
            panic!("Expected DkgPrivateShares, got {:?}", alternate.msg);
        };
        let ciphertext = msg
            .shares
            .iter_mut()
            .find_map(|(_, shares)| shares.get_mut(&victim_key_id))
            .expect("the equivocator's private shares include the victim's key");
        ciphertext[0] ^= 1;

        for (i, signer) in signers.iter_mut().enumerate() {
            let inbound: Vec<Packet> = private_shares
                .iter()
                .enumerate()
                .map(|(j, packet)| {
                    if i == victim && j == equivocator {
                        alternate.clone()
                    } else {
                        packet.clone()
                    }
                })
                .collect();
            let outbound = signer.process_inbound_messages(&inbound, &mut rng).unwrap();
            assert!(outbound.is_empty());
        }

        let mut done = None;
        for packet in &private_shares {
            let (outbound, result) = coordinators[0].process(packet).unwrap();
            assert!(result.is_none());
            if outbound.is_some() {
                done = outbound;
            }
        }
        let done = done.expect("coordinator should send DkgPrivateSharesDone");
        assert!(matches!(done.msg, Message::DkgPrivateSharesDone(_)));

        let mut acks = vec![];
        for signer in signers.iter_mut() {
            acks.extend(
                signer
                    .process_inbound_messages(std::slice::from_ref(&done), &mut rng)
                    .unwrap(),
            );
        }
        assert_eq!(acks.len(), signers.len());

        let mut results = vec![];
        for ack in &acks {
            let (outbound, result) = coordinators[0].process(ack).unwrap();
            assert!(outbound.is_none(), "no DkgEndBegin may be sent");
            results.extend(result);
        }
        assert_eq!(results.len(), 1);
        let OperationResult::DkgError(DkgError::DkgPrivateSharesMismatch(signer_ids)) = &results[0]
        else {
            panic!(
                "Expected DkgError::DkgPrivateSharesMismatch, got {:?}",
                results[0]
            );
        };
        assert_eq!(signer_ids, &vec![signers[victim].signer_id]);
        assert_eq!(coordinators[0].get_state(), State::Idle);
    }

    /// Signers must refuse to complete DKG when the coordinator's `DkgEndBegin` echoes a private
    /// shares digest that differs from their own, and the coordinator must report the refusals
    /// without treating the refusing signers as malicious.
    pub fn end_begin_digest_mismatch<Coordinator: CoordinatorTrait, SignerType: SignerTrait>(
        num_signers: u32,
        keys_per_signer: u32,
    ) {
        let (mut coordinators, mut signers) =
            setup::<Coordinator, SignerType>(num_signers, keys_per_signer);
        let mut rng = OsRng;

        let dkg_begin = coordinators[0].start_dkg_round(None).unwrap();
        let mut outbound = vec![dkg_begin];
        for _ in 0..4 {
            let (next, results) = feedback_messages(&mut coordinators, &mut signers, &outbound);
            assert!(results.is_empty());
            outbound = next;
        }
        assert_eq!(outbound.len(), 1);

        let mut end_begin = outbound[0].clone();
        let Message::DkgEndBegin(ref mut msg) = end_begin.msg else {
            panic!("Expected DkgEndBegin, got {:?}", end_begin.msg);
        };
        msg.private_shares_digest[0] ^= 1;

        let mut dkg_ends = vec![];
        for signer in signers.iter_mut() {
            let outbound = signer
                .process_inbound_messages(std::slice::from_ref(&end_begin), &mut rng)
                .unwrap();
            assert_eq!(outbound.len(), 1);
            let Message::DkgEnd(ref dkg_end) = outbound[0].msg else {
                panic!("Expected DkgEnd, got {:?}", outbound[0].msg);
            };
            assert_eq!(
                dkg_end.status,
                DkgStatus::Failure(DkgFailure::PrivateSharesDigestMismatch)
            );
            assert_eq!(signer.state, SignerState::Idle);
            dkg_ends.extend(outbound);
        }

        let mut results = vec![];
        for dkg_end in &dkg_ends {
            let (_, result) = coordinators[0].process(dkg_end).unwrap();
            results.extend(result);
        }
        assert_eq!(results.len(), 1);
        let OperationResult::DkgError(DkgError::DkgEndFailure {
            reported_failures,
            malicious_signers,
        }) = &results[0]
        else {
            panic!("Expected DkgError::DkgEndFailure, got {:?}", results[0]);
        };
        assert_eq!(reported_failures.len(), signers.len());
        assert!(reported_failures
            .values()
            .all(|failure| matches!(failure, DkgFailure::PrivateSharesDigestMismatch)));
        assert!(malicious_signers.is_empty());
    }

    /// An honest signer must derive the key set it interpolates over from the public key
    /// assignment, not from the request (#259): every relayed `NonceResponse` must carry exactly
    /// its signer's configured key IDs.  A request in which any of them is altered gets no
    /// signature share from anyone, and the untampered request still signs.
    pub fn sign_request_with_wrong_key_ids<
        Coordinator: CoordinatorTrait,
        SignerType: SignerTrait,
    >(
        num_signers: u32,
        keys_per_signer: u32,
    ) {
        assert!(num_signers >= 3 && keys_per_signer >= 2);
        let (mut coordinators, mut signers) =
            run_dkg::<Coordinator, SignerType>(num_signers, keys_per_signer);
        let mut rng = OsRng;

        let nonce_request = coordinators[0]
            .start_signing_round(
                b"key ids come from the configuration",
                SignatureType::Frost,
                None,
            )
            .unwrap();
        let (outbound, results) =
            feedback_messages(&mut coordinators, &mut signers, &[nonce_request]);
        assert!(results.is_empty());
        assert_eq!(outbound.len(), 1);
        let request = outbound[0].clone();
        assert!(matches!(request.msg, Message::SignatureShareRequest(_)));

        type Tamper = fn(&mut Vec<crate::net::NonceResponse>);
        let tampers: [(&str, Tamper); 5] = [
            ("a key dropped", |nrs| {
                nrs[1].key_ids.pop();
            }),
            ("a key added from another signer", |nrs| {
                let foreign = nrs[2].key_ids[0];
                nrs[1].key_ids.push(foreign);
            }),
            ("a key replaced by another signer's", |nrs| {
                nrs[1].key_ids[0] = nrs[2].key_ids[0];
            }),
            // The configured set, with one key repeated: only the duplicate check catches this.
            ("a key repeated", |nrs| {
                let repeated = nrs[1].key_ids[0];
                nrs[1].key_ids.push(repeated);
            }),
            // The union of keys is unchanged, so only the per-signer comparison catches this.
            ("two signers' key lists swapped", |nrs| {
                let (a, b) = (nrs[1].key_ids.clone(), nrs[2].key_ids.clone());
                nrs[1].key_ids = b;
                nrs[2].key_ids = a;
            }),
        ];

        for (name, tamper) in tampers {
            let mut bad = request.clone();
            let Message::SignatureShareRequest(ref mut msg) = bad.msg else {
                unreachable!();
            };
            tamper(&mut msg.nonce_responses);
            for signer in &signers {
                let mut signer = signer.clone();
                let result = signer.process(&bad, &mut rng);
                assert!(
                    matches!(result, Err(SignerError::InvalidNonceResponse)),
                    "signer {} accepted a request with {name}: {result:?}",
                    signer.signer_id
                );
            }
        }

        // The untampered request still gets a share from every signer in its signing set, and
        // nothing from the others.
        let Message::SignatureShareRequest(ref msg) = request.msg else {
            unreachable!();
        };
        let signing_set: Vec<u32> = msg.nonce_responses.iter().map(|nr| nr.signer_id).collect();
        for signer in signers.iter_mut() {
            let outbound = signer.process(&request, &mut rng).unwrap();
            if signing_set.contains(&signer.signer_id) {
                assert!(
                    matches!(outbound.as_slice(), [Message::SignatureShareResponse(_)]),
                    "signer {} did not sign the untampered request: {outbound:?}",
                    signer.signer_id
                );
            } else {
                assert!(outbound.is_empty());
            }
        }
    }

    /// Run `body` in a child copy of this test binary, filtered to `test_name`, and assert that it
    /// exited cleanly.  An abort (a panic inside a callback that cannot unwind) kills the whole
    /// process, which `catch_unwind` cannot observe; a child process turns it into an ordinary
    /// failure of this test.  `test_name` is the test's path as the harness prints it.  The child
    /// is this same binary, so it already has the parent's features (e.g. `with_v1`); there is
    /// nothing to pass.
    pub fn in_subprocess(test_name: &str, body: impl FnOnce()) {
        const CHILD: &str = "WSTS_TEST_IN_SUBPROCESS";
        if std::env::var_os(CHILD).is_some() {
            body();
            return;
        }
        let status = std::process::Command::new(std::env::current_exe().unwrap())
            .args([test_name, "--exact", "--test-threads=1"])
            .env(CHILD, "1")
            .status()
            .unwrap();
        assert!(
            status.success(),
            "{test_name} failed in a subprocess: {status}"
        );
    }

    /// Inputs that used to abort a v1 signer process, or make any signer interpolate over a key
    /// set other than the configured one, are refused instead.
    ///
    /// Part 1, a coordinator tampering with the relayed `SignatureShareRequest`: every change to
    /// a relayed `NonceResponse`'s key IDs is refused by every signer, and a dropped nonce, which
    /// leaves the key IDs intact, no longer aborts a v1 signer (it used to give `multimult` more
    /// scalars than points inside a callback that cannot unwind).  Part 2, a malicious signer
    /// repeating one of its own key IDs: the coordinator must not relay it.
    ///
    /// Run it under `in_subprocess`: on unfixed code the failure is a process abort.
    ///
    /// Each of v1's three signing paths computes the aggregate nonce on its own, so every part is
    /// run for Frost, Schnorr and Taproot requests.
    pub fn v1_abort_inputs_are_refused<Coordinator: CoordinatorTrait, SignerType: SignerTrait>(
        num_signers: u32,
        keys_per_signer: u32,
    ) {
        for signature_type in [
            SignatureType::Frost,
            SignatureType::Schnorr,
            SignatureType::Taproot(None),
        ] {
            v1_abort_inputs_are_refused_for::<Coordinator, SignerType>(
                num_signers,
                keys_per_signer,
                signature_type,
            );
        }
    }

    fn v1_abort_inputs_are_refused_for<Coordinator: CoordinatorTrait, SignerType: SignerTrait>(
        num_signers: u32,
        keys_per_signer: u32,
        signature_type: SignatureType,
    ) {
        assert!(num_signers >= 3 && keys_per_signer >= 2);
        let mut rng = OsRng;

        // Part 1: the coordinator tampers with the relayed request.
        let (mut coordinators, mut signers) =
            run_dkg::<Coordinator, SignerType>(num_signers, keys_per_signer);
        let nonce_request = coordinators[0]
            .start_signing_round(b"v1 abort inputs", signature_type, None)
            .unwrap();
        let (outbound, _) = feedback_messages(&mut coordinators, &mut signers, &[nonce_request]);
        assert_eq!(outbound.len(), 1);
        let request = outbound[0].clone();
        assert!(matches!(request.msg, Message::SignatureShareRequest(_)));

        type Tamper = fn(&mut Vec<crate::net::NonceResponse>);
        let key_id_tampers: [(&str, Tamper); 5] = [
            ("a key dropped", |nrs| {
                nrs[1].key_ids.pop();
            }),
            ("a key added from another signer", |nrs| {
                let foreign = nrs[2].key_ids[0];
                nrs[1].key_ids.push(foreign);
            }),
            ("a key replaced by another signer's", |nrs| {
                nrs[1].key_ids[0] = nrs[2].key_ids[0];
            }),
            ("a key repeated", |nrs| {
                let repeated = nrs[1].key_ids[0];
                nrs[1].key_ids.push(repeated);
            }),
            ("two signers' key lists swapped", |nrs| {
                let (a, b) = (nrs[1].key_ids.clone(), nrs[2].key_ids.clone());
                nrs[1].key_ids = b;
                nrs[2].key_ids = a;
            }),
        ];
        for (name, tamper) in key_id_tampers {
            let mut bad = request.clone();
            let Message::SignatureShareRequest(ref mut msg) = bad.msg else {
                unreachable!();
            };
            tamper(&mut msg.nonce_responses);
            for signer in &signers {
                let mut signer = signer.clone();
                let result = signer.process(&bad, &mut rng);
                assert!(
                    matches!(result, Err(SignerError::InvalidNonceResponse)),
                    "signer {} accepted a {signature_type:?} request with {name}: {result:?}",
                    signer.signer_id
                );
            }
        }

        // These keep the key IDs equal to the configuration, so only the count of nonces is wrong.
        // Moving one leaves even their total right.
        let nonce_tampers: [(&str, Tamper); 3] = [
            ("a nonce dropped", |nrs| {
                nrs[1].nonces.pop();
            }),
            ("a nonce repeated", |nrs| {
                let repeated = nrs[1].nonces[0].clone();
                nrs[1].nonces.push(repeated);
            }),
            ("a nonce moved to another signer", |nrs| {
                let moved = nrs[1].nonces.pop().unwrap();
                nrs[2].nonces.insert(0, moved);
            }),
        ];
        for (name, tamper) in nonce_tampers {
            let mut bad = request.clone();
            let Message::SignatureShareRequest(ref mut msg) = bad.msg else {
                unreachable!();
            };
            tamper(&mut msg.nonce_responses);
            for signer in &signers {
                let mut signer = signer.clone();
                let result = signer.process(&bad, &mut rng);
                assert!(
                    matches!(result, Err(SignerError::InvalidNonceResponse)),
                    "signer {} accepted a {signature_type:?} request with {name}: {result:?}",
                    signer.signer_id
                );
            }
        }

        // Part 2: a malicious signer repeats one of its own key IDs.
        let (mut coordinators, mut signers) =
            run_dkg::<Coordinator, SignerType>(num_signers, keys_per_signer);
        let nonce_request = coordinators[0]
            .start_signing_round(b"v1 abort inputs", signature_type, None)
            .unwrap();
        let (outbound, _) = feedback_mutated_messages_with_errors(
            &mut coordinators,
            &mut signers,
            &[nonce_request],
            |signer, msgs| {
                if signer.signer_id != 0 {
                    return msgs;
                }
                msgs.into_iter()
                    .map(|mut packet| {
                        if let Message::NonceResponse(ref mut nr) = packet.msg {
                            let repeated = nr.key_ids[0];
                            nr.key_ids.push(repeated);
                        }
                        packet
                    })
                    .collect()
            },
        )
        .unwrap();
        for packet in &outbound {
            if let Message::SignatureShareRequest(ref msg) = packet.msg {
                for nr in &msg.nonce_responses {
                    let unique: HashSet<u32> = nr.key_ids.iter().copied().collect();
                    assert_eq!(
                        unique.len(),
                        nr.key_ids.len(),
                        "the coordinator relayed signer {}'s repeated key ID in a {signature_type:?} round",
                        nr.signer_id
                    );
                }
            }
        }
        for signer in signers.iter_mut() {
            let _ = signer.process_inbound_messages(&outbound, &mut rng);
        }
    }

    /// The key a signer holds: its group key and every party's private key shares
    fn held_key<SignerType: SignerTrait>(signer: &Signer<SignerType>) -> (Point, Vec<String>) {
        let state = signer.signer.save();
        let shares = state
            .parties
            .iter()
            .map(|(id, party)| format!("{id}:{:?}", party.private_keys))
            .collect();
        (state.group_key, shares)
    }

    /// Feed `messages` around until nothing more is sent, letting `signer_mutator` change or drop
    /// what each signer sends, and return every operation result
    fn drive<
        Coordinator: CoordinatorTrait,
        SignerType: SignerTrait,
        F: Fn(&Signer<SignerType>, Vec<Packet>) -> Vec<Packet>,
    >(
        coordinators: &mut [Coordinator],
        signers: &mut [Signer<SignerType>],
        messages: &[Packet],
        signer_mutator: F,
    ) -> Vec<OperationResult> {
        let mut pending = messages.to_vec();
        let mut results = vec![];
        for _ in 0..16 {
            if pending.is_empty() {
                break;
            }
            let (next, mut round_results) =
                feedback_mutated_messages(coordinators, signers, &pending, &signer_mutator);
            results.append(&mut round_results);
            pending = next;
        }
        results
    }

    /// Run a DKG round to completion and assert it produced a new key
    fn rekey<Coordinator: CoordinatorTrait, SignerType: SignerTrait>(
        coordinators: &mut [Coordinator],
        signers: &mut [Signer<SignerType>],
    ) -> KeyState {
        let start = coordinators[0].start_dkg_round(None).unwrap();
        let results = drive(coordinators, signers, &[start], |_, msgs| msgs);
        let [OperationResult::Dkg(aggregate_public_key)] = results.as_slice() else {
            panic!("expected one Dkg result, got {results:?}");
        };
        let key = coordinators[0].get_key().cloned().unwrap();
        assert_eq!(key.aggregate_public_key, *aggregate_public_key);
        assert_eq!(key.dkg_id, coordinators[0].save().current_dkg_id);
        key
    }

    const MSG: &[u8] = b"signing continues under the held key";

    /// A DKG round that fails, at any stage, leaves the key on the coordinators and the signers
    /// exactly as it was, and signing continues under it (#249).  Then re-keying still works.
    pub fn failed_rekey_keeps_key<Coordinator: CoordinatorTrait, SignerType: SignerTrait>(
        num_signers: u32,
        keys_per_signer: u32,
    ) {
        type Mutator<S> = fn(&Signer<S>, Vec<Packet>) -> Vec<Packet>;
        let failures: [(&str, Mutator<SignerType>); 2] = [
            ("a private share corrupted", |signer, msgs| {
                if signer.signer_id != 0 {
                    return msgs;
                }
                msgs.into_iter()
                    .map(|mut packet| {
                        if let Message::DkgPrivateShares(ref mut shares) = packet.msg {
                            for (_, encrypted) in shares.shares.iter_mut() {
                                for bytes in encrypted.values_mut() {
                                    let last = bytes.len() - 1;
                                    bytes[last] ^= 1;
                                }
                            }
                        }
                        packet
                    })
                    .collect()
            }),
            (
                "a different public share sent to one signer",
                |signer, msgs| {
                    if signer.signer_id != 0 {
                        return msgs;
                    }
                    msgs.into_iter()
                        .map(|mut packet| {
                            if let Message::DkgPublicShares(ref mut shares) = packet.msg {
                                // reorder the commitments: still valid, but a different message, so
                                // the public shares digests disagree
                                shares.comms.reverse();
                                if shares.comms.len() < 2 {
                                    shares.comms.push(shares.comms[0].clone());
                                }
                            }
                            packet
                        })
                        .collect()
                },
            ),
        ];

        for (name, failure) in failures {
            let (mut coordinators, mut signers) =
                run_dkg::<Coordinator, SignerType>(num_signers, keys_per_signer);
            let key = coordinators[0].get_key().cloned().unwrap();
            let held: Vec<_> = signers.iter().map(held_key).collect();

            let start = coordinators[0].start_dkg_round(None).unwrap();
            let results = drive(&mut coordinators, &mut signers, &[start], failure);
            assert!(
                !results
                    .iter()
                    .any(|result| matches!(result, OperationResult::Dkg(_))),
                "{name}: the round should not succeed, got {results:?}"
            );

            for coordinator in &coordinators {
                assert_eq!(coordinator.get_key(), Some(&key), "{name}: coordinator key");
            }
            for (signer, held) in signers.iter().zip(&held) {
                assert_eq!(
                    &held_key(signer),
                    held,
                    "{name}: signer {} key",
                    signer.signer_id
                );
                assert_eq!(signer.key_dkg_id, Some(key.dkg_id), "{name}: signer key id");
            }

            run_sign(&mut coordinators, &mut signers, MSG, SignatureType::Frost);
            run_sign(&mut coordinators, &mut signers, MSG, SignatureType::Schnorr);

            for coordinator in coordinators.iter_mut() {
                coordinator.reset();
            }
            let new_key = rekey(&mut coordinators, &mut signers);
            assert!(new_key.dkg_id > key.dkg_id, "{name}");
            run_sign(&mut coordinators, &mut signers, MSG, SignatureType::Frost);
        }
    }

    /// A failed `compute_secrets` leaves the signer's key untouched, in every party
    pub fn failed_compute_secrets_keeps_key<
        Coordinator: CoordinatorTrait,
        SignerType: SignerTrait,
    >() {
        let (coordinators, mut signers) = run_dkg::<Coordinator, SignerType>(4, 2);
        let key = coordinators[0].get_key().cloned().unwrap();
        for signer in signers.iter_mut() {
            let before = held_key(signer);
            let result = signer.signer.compute_secrets(
                &HashMap::new(),
                &key.party_polynomials,
                &key.dkg_id.to_be_bytes(),
            );
            assert!(result.is_err());
            assert_eq!(held_key(signer), before, "signer {}", signer.signer_id);
        }
    }

    /// A DKG round that stalls, at any stage, does not stop signing: a signing request for the held
    /// key abandons the round on every component, with no `reset`, and a later round still works
    /// (I6′).
    pub fn stuck_rekey_abandoned_by_signing<
        Coordinator: CoordinatorTrait,
        SignerType: SignerTrait,
    >(
        num_signers: u32,
        keys_per_signer: u32,
    ) {
        type Drop = fn(&Message) -> bool;
        let stalls: [(&str, Drop); 4] = [
            ("no DkgPublicShares", |msg| {
                matches!(msg, Message::DkgPublicShares(_))
            }),
            ("no DkgPublicSharesDoneAck", |msg| {
                matches!(msg, Message::DkgPublicSharesDoneAck(_))
            }),
            ("no DkgPrivateSharesDoneAck", |msg| {
                matches!(msg, Message::DkgPrivateSharesDoneAck(_))
            }),
            ("no DkgEnd", |msg| matches!(msg, Message::DkgEnd(_))),
        ];
        for (name, drop) in stalls {
            let (mut coordinators, mut signers) =
                run_dkg::<Coordinator, SignerType>(num_signers, keys_per_signer);
            let key = coordinators[0].get_key().cloned().unwrap();

            let start = coordinators[0].start_dkg_round(None).unwrap();
            let results = drive(&mut coordinators, &mut signers, &[start], |signer, msgs| {
                if signer.signer_id != 0 {
                    return msgs;
                }
                msgs.into_iter()
                    .filter(|packet| !drop(&packet.msg))
                    .collect()
            });
            assert!(results.is_empty(), "{name}: {results:?}");
            assert!(
                coordinators[0].get_state().is_dkg(),
                "{name}: the round should be stuck, coordinator is {:?}",
                coordinators[0].get_state()
            );

            run_sign(&mut coordinators, &mut signers, MSG, SignatureType::Frost);
            run_sign(
                &mut coordinators,
                &mut signers,
                MSG,
                SignatureType::Taproot(None),
            );
            assert_eq!(coordinators[0].get_key(), Some(&key), "{name}");

            let new_key = rekey(&mut coordinators, &mut signers);
            assert!(new_key.dkg_id > key.dkg_id, "{name}");
            assert_ne!(
                new_key.aggregate_public_key, key.aggregate_public_key,
                "{name}"
            );
            run_sign(&mut coordinators, &mut signers, MSG, SignatureType::Frost);
        }
    }

    /// `reset` abandons a round in progress and keeps the key
    pub fn reset_keeps_key<Coordinator: CoordinatorTrait, SignerType: SignerTrait>() {
        let (mut coordinators, mut signers) = run_dkg::<Coordinator, SignerType>(4, 2);
        let key = coordinators[0].get_key().cloned().unwrap();
        let start = coordinators[0].start_dkg_round(None).unwrap();
        let _ = feedback_messages(&mut coordinators, &mut signers, &[start]);
        for coordinator in coordinators.iter_mut() {
            coordinator.reset();
            assert_eq!(coordinator.get_key(), Some(&key));
            assert_eq!(coordinator.get_state(), State::Idle);
        }
        run_sign(&mut coordinators, &mut signers, MSG, SignatureType::Frost);
    }

    /// Repeated DKG rounds on the same objects each succeed, replace the key, and sign under the
    /// new one (#250)
    pub fn repeated_rekey<Coordinator: CoordinatorTrait, SignerType: SignerTrait>() {
        let (mut coordinators, mut signers) = run_dkg::<Coordinator, SignerType>(4, 2);
        let mut key = coordinators[0].get_key().cloned().unwrap();
        for _ in 0..2 {
            let new_key = rekey(&mut coordinators, &mut signers);
            assert_eq!(new_key.dkg_id, key.dkg_id + 1);
            assert_ne!(new_key.aggregate_public_key, key.aggregate_public_key);
            for signer in &signers {
                assert_eq!(signer.key_dkg_id, Some(new_key.dkg_id));
                assert_eq!(Signer::<SignerType>::load(&signer.save()).unwrap(), *signer);
            }
            for coordinator in &coordinators {
                // compared as saved: the aggregator is rebuilt for each signature, not saved
                let saved = coordinator.save();
                assert_eq!(Coordinator::load(&saved).save(), saved);
                assert_eq!(coordinator.get_key(), Some(&new_key));
            }
            run_sign(&mut coordinators, &mut signers, MSG, SignatureType::Frost);
            key = new_key;
        }
    }

    /// Run a DKG round that every signer completes and the coordinator doesn't, because signer 0's
    /// `DkgEnd` is lost.  The coordinator is left waiting for it.
    fn rekey_losing_a_dkg_end<Coordinator: CoordinatorTrait, SignerType: SignerTrait>(
        coordinators: &mut [Coordinator],
        signers: &mut [Signer<SignerType>],
    ) {
        let start = coordinators[0].start_dkg_round(None).unwrap();
        let results = drive(coordinators, signers, &[start], |signer, msgs| {
            msgs.into_iter()
                .filter(|p| signer.signer_id != 0 || !matches!(p.msg, Message::DkgEnd(_)))
                .collect()
        });
        assert!(results.is_empty(), "{results:?}");
        assert_eq!(coordinators[0].get_state(), State::DkgEndGather);
        for signer in signers.iter() {
            assert_eq!(signer.key_dkg_id, Some(signer.dkg_id));
        }
    }

    /// However many rounds the signers complete and the coordinator doesn't, a signer holds at most
    /// two keys, one of them the coordinator's, and signing under that one goes on (#249)
    pub fn split_rounds_keep_the_coordinators_key<
        Coordinator: CoordinatorTrait,
        SignerType: SignerTrait,
    >() {
        let (mut coordinators, mut signers) = run_dkg::<Coordinator, SignerType>(4, 2);
        let key = coordinators[0].get_key().cloned().unwrap();
        let shares: Vec<_> = signers.iter().map(held_key).collect();

        for _ in 0..3 {
            rekey_losing_a_dkg_end(&mut coordinators, &mut signers);
            for coordinator in coordinators.iter_mut() {
                assert_eq!(coordinator.get_key(), Some(&key));
                coordinator.reset();
            }
            for signer in &signers {
                assert_eq!(signer.held_key_dkg_ids(), [signer.dkg_id, key.dkg_id]);
                assert_eq!(Signer::<SignerType>::load(&signer.save()).unwrap(), *signer);
            }
        }

        // the last DkgBegin named the coordinator's key, so the signers went back to it
        let start = coordinators[0].start_dkg_round(None).unwrap();
        assert!(
            matches!(&start.msg, Message::DkgBegin(begin) if begin.key_dkg_id == Some(key.dkg_id))
        );
        let _ = feedback_messages(&mut coordinators, &mut signers, &[start]);
        for (signer, shares) in signers.iter().zip(&shares) {
            assert_eq!(signer.held_key_dkg_ids(), [key.dkg_id]);
            assert_eq!(held_key(signer), *shares);
        }

        // sign under the older of two keys, each way
        rekey_losing_a_dkg_end_after_reset(&mut coordinators, &mut signers);
        for signature_type in [
            SignatureType::Frost,
            SignatureType::Schnorr,
            SignatureType::Taproot(None),
        ] {
            run_sign(&mut coordinators, &mut signers, MSG, signature_type);
        }

        // a round that completes everywhere replaces it, once the coordinator is seen to have it
        let new_key = rekey(&mut coordinators, &mut signers);
        for signer in &signers {
            assert_eq!(signer.held_key_dkg_ids(), [new_key.dkg_id, key.dkg_id]);
        }
        run_sign(&mut coordinators, &mut signers, MSG, SignatureType::Frost);
        for signer in &signers {
            assert_eq!(signer.held_key_dkg_ids(), [new_key.dkg_id]);
        }
    }

    /// [`rekey_losing_a_dkg_end`] on coordinators that are in the middle of a round
    fn rekey_losing_a_dkg_end_after_reset<
        Coordinator: CoordinatorTrait,
        SignerType: SignerTrait,
    >(
        coordinators: &mut [Coordinator],
        signers: &mut [Signer<SignerType>],
    ) {
        for coordinator in coordinators.iter_mut() {
            coordinator.reset();
        }
        rekey_losing_a_dkg_end(coordinators, signers);
    }

    /// A coordinator that holds no key, e.g. one that lost its state, does not make the signers
    /// drop theirs: the key can still be restored and signed under
    pub fn keyless_coordinator_does_not_drop_keys<
        Coordinator: CoordinatorTrait,
        SignerType: SignerTrait,
    >() {
        let (coordinators, mut signers) = run_dkg::<Coordinator, SignerType>(4, 2);
        let key = coordinators[0].get_key().cloned().unwrap();

        let mut state = Coordinator::new(coordinators[0].get_config()).save();
        state.current_dkg_id = key.dkg_id;
        let mut keyless = [Coordinator::load(&state)];
        for _ in 0..3 {
            rekey_losing_a_dkg_end_after_reset(&mut keyless, &mut signers);
            assert!(keyless[0].get_key().is_none());
            for signer in &signers {
                assert_eq!(signer.held_key_dkg_ids(), [signer.dkg_id, key.dkg_id]);
            }
        }

        let mut restored = [with_installed_key(&coordinators[0])];
        run_sign(&mut restored, &mut signers, MSG, SignatureType::Frost);
    }

    /// A signing request drops the keys older than the one it names and never a newer one, so a
    /// replayed request can't cost a signer the current key.  And the two keys never share a nonce.
    pub fn replayed_request_keeps_the_newer_key<
        Coordinator: CoordinatorTrait,
        SignerType: SignerTrait,
    >() {
        let (mut coordinators, mut signers) = run_dkg::<Coordinator, SignerType>(4, 2);
        let mut rng = OsRng;
        let old_key = coordinators[0].get_key().cloned().unwrap();
        let old_request = coordinators[0]
            .clone()
            .start_signing_round(MSG, SignatureType::Frost, None)
            .unwrap();
        let new_key = rekey(&mut coordinators, &mut signers);
        let new_request = coordinators[0]
            .start_signing_round(MSG, SignatureType::Frost, None)
            .unwrap();

        for signer in signers.iter_mut() {
            let nonces = |out: &[Message]| match out {
                [Message::NonceResponse(response)] => response.nonces.clone(),
                other => panic!("expected one NonceResponse, got {other:?}"),
            };
            let both = [new_key.dkg_id, old_key.dkg_id];
            assert_eq!(signer.held_key_dkg_ids(), both);
            assert!(signer.keys_have_distinct_nonces());

            let old_nonces = nonces(&signer.process(&old_request, &mut rng).unwrap());
            assert_eq!(signer.held_key_dkg_ids(), both);
            assert!(signer.keys_have_distinct_nonces());

            let new_nonces = nonces(&signer.process(&new_request, &mut rng).unwrap());
            assert_ne!(old_nonces, new_nonces);
            assert_eq!(signer.held_key_dkg_ids(), [new_key.dkg_id]);

            // and a request for the key it dropped is refused
            assert!(signer.process(&old_request, &mut rng).unwrap().is_empty());
        }
        coordinators[0].reset();
        run_sign(&mut coordinators, &mut signers, MSG, SignatureType::Frost);
    }

    /// A signing request that was answered before a DKG round started does not end that round when
    /// it is delivered again, on a signer or a coordinator.  A new one does.
    pub fn replayed_request_does_not_end_a_later_round<
        Coordinator: CoordinatorTrait,
        SignerType: SignerTrait,
    >() {
        let (mut coordinators, mut signers) = run_dkg::<Coordinator, SignerType>(4, 2);
        let mut rng = OsRng;
        let old_request = coordinators[0]
            .clone()
            .start_signing_round(MSG, SignatureType::Frost, None)
            .unwrap();
        run_sign(&mut coordinators, &mut signers, MSG, SignatureType::Frost);

        // before every step of the round, everyone gets the old request again
        let mut pending = vec![coordinators[0].start_dkg_round(None).unwrap()];
        let mut results = vec![];
        while !pending.is_empty() {
            let (next, mut new_results) =
                feedback_messages(&mut coordinators, &mut signers, &pending);
            results.append(&mut new_results);
            pending = next;
            if !results.is_empty() {
                break;
            }
            for signer in signers.iter_mut().filter(|signer| signer.state.is_dkg()) {
                let before = signer.clone();
                assert!(signer.process(&old_request, &mut rng).unwrap().is_empty());
                assert_eq!(*signer, before);
            }
            for coordinator in coordinators.iter_mut() {
                let before = coordinator.save();
                assert!(before.state.is_dkg());
                let _ = coordinator.process(&old_request);
                assert_eq!(coordinator.save(), before);
            }
        }
        assert!(
            matches!(results.as_slice(), [OperationResult::Dkg(_)]),
            "{results:?}"
        );
        run_sign(&mut coordinators, &mut signers, MSG, SignatureType::Frost);

        // a request made during the round ends it, on another coordinator too
        let start = coordinators[0].start_dkg_round(None).unwrap();
        let _ = feedback_messages(&mut coordinators, &mut signers, &[start]);
        let request = coordinators[0]
            .start_signing_round(MSG, SignatureType::Frost, None)
            .unwrap();
        assert!(coordinators[1].get_state().is_dkg());
        let _ = coordinators[1].process(&request).unwrap();
        assert!(!coordinators[1].get_state().is_dkg());
        for signer in signers.iter_mut() {
            assert!(signer.state.is_dkg());
            assert_eq!(signer.process(&request, &mut rng).unwrap().len(), 1);
            assert_eq!(signer.state, SignerState::SignGather);
        }
    }

    /// A signer that made a nonce for one of its two keys, and one signing round, does not sign
    /// under the other key or in another round
    pub fn signing_round_is_bound_to_its_key<
        Coordinator: CoordinatorTrait,
        SignerType: SignerTrait,
    >() {
        let (mut coordinators, mut signers) = run_dkg::<Coordinator, SignerType>(4, 2);
        let mut rng = OsRng;
        let private_key = coordinators[0].get_config().message_private_key;
        let mut old = [coordinators[0].clone()];
        let new_key = rekey(&mut coordinators, &mut signers);

        let start = old[0]
            .start_signing_round(MSG, SignatureType::Frost, None)
            .unwrap();
        let (outbound, _) = feedback_messages(&mut old, &mut signers, &[start]);
        let [Packet {
            msg: Message::SignatureShareRequest(request),
            ..
        }] = outbound.as_slice()
        else {
            panic!("expected one SignatureShareRequest, got {outbound:?}");
        };
        let changes: [fn(&mut SignatureShareRequest, u64); 3] = [
            |request, new_dkg_id| request.dkg_id = new_dkg_id,
            |request, _| request.sign_id += 1,
            |request, _| request.sign_iter_id += 1,
        ];
        let others = changes.map(|change| {
            let mut other = request.clone();
            change(&mut other, new_key.dkg_id);
            let msg = Message::SignatureShareRequest(other);
            Packet {
                version: WIRE_VERSION,
                sig: msg.sign(&private_key).unwrap(),
                msg,
            }
        });
        let chosen: HashSet<u32> = request
            .nonce_responses
            .iter()
            .map(|response| response.signer_id)
            .collect();
        assert!(!chosen.is_empty());
        for signer in signers
            .iter_mut()
            .filter(|signer| chosen.contains(&signer.signer_id))
        {
            assert_eq!(signer.held_key_dkg_ids().len(), 2);
            // a signer restored in the middle of the round behaves the same
            *signer = Signer::load(&signer.save()).unwrap();
            for other in &others {
                assert!(signer.process(other, &mut rng).unwrap().is_empty());
            }
            assert_eq!(signer.process(&outbound[0], &mut rng).unwrap().len(), 1);
        }
    }

    /// Round ids only go up, on every component (#253), and a signing request is honoured only for
    /// the key held
    pub fn dkg_ids_strictly_increase<Coordinator: CoordinatorTrait, SignerType: SignerTrait>() {
        let mut rng = OsRng;
        let (mut coordinators, mut signers) = run_dkg::<Coordinator, SignerType>(4, 2);
        let key_dkg_id = coordinators[0].get_key().unwrap().dkg_id;
        let private_key = coordinators[0].get_config().message_private_key;
        let packet = |msg: Message| Packet {
            version: WIRE_VERSION,
            sig: msg.sign(&private_key).unwrap(),
            msg,
        };
        let dkg_begin = |dkg_id| {
            packet(Message::DkgBegin(DkgBegin {
                dkg_id,
                key_dkg_id: Some(key_dkg_id),
            }))
        };

        // the coordinator refuses to start a round at or below the key's
        assert!(matches!(
            coordinators[0].start_dkg_round(Some(key_dkg_id)),
            Err(Error::StaleDkgId(..))
        ));
        assert_eq!(coordinators[0].get_state(), State::Idle);
        // nor does a follower, or a signer, start one
        let (out, result) = coordinators[1].process(&dkg_begin(key_dkg_id)).unwrap();
        assert!(out.is_none() && result.is_none());
        assert_eq!(coordinators[1].get_state(), State::Idle);
        for signer in signers.iter_mut() {
            assert!(signer
                .process(&dkg_begin(key_dkg_id), &mut rng)
                .unwrap()
                .is_empty());
            assert_eq!(signer.state, SignerState::Idle);
        }

        // mid-round, a replayed or older DkgBegin does not reset a signer
        let start = coordinators[0].start_dkg_round(None).unwrap();
        let Message::DkgBegin(DkgBegin { dkg_id: round, .. }) = start.msg else {
            panic!("expected DkgBegin");
        };
        for signer in signers.iter_mut() {
            signer.process(&start, &mut rng).unwrap();
            let before = signer.clone();
            for replay in [round, key_dkg_id] {
                assert!(signer
                    .process(&dkg_begin(replay), &mut rng)
                    .unwrap()
                    .is_empty());
                assert_eq!(*signer, before, "DkgBegin {replay} must be ignored");
            }

            // and a signing request for a key it does not hold neither signs nor abandons
            let nonce_request = packet(Message::NonceRequest(NonceRequest {
                dkg_id: round,
                sign_id: 1,
                sign_iter_id: 1,
                message: MSG.to_vec(),
                signature_type: SignatureType::Frost,
            }));
            assert!(signer.process(&nonce_request, &mut rng).unwrap().is_empty());
            assert_eq!(
                *signer, before,
                "a NonceRequest for another key must be ignored"
            );
        }
    }

    /// A coordinator given its key in a `SavedState`, with no DKG run on it, signs with exactly
    /// the key's signers, and `KeyState::new` checks the key
    pub fn restored_key_signs<Coordinator: CoordinatorTrait, SignerType: SignerTrait>() {
        let (coordinators, mut signers) = run_dkg::<Coordinator, SignerType>(5, 2);
        let key = coordinators[0].get_key().cloned().unwrap();
        let config = coordinators[0].get_config();
        let polys: Vec<(u32, PolyCommitment)> = key.party_polynomials.clone().into_iter().collect();
        let restore = |signer_ids: HashSet<u32>, last_sign_id| -> Coordinator {
            let mut key = key.clone();
            key.signer_ids = signer_ids;
            restore_key(&config, key, last_sign_id).unwrap()
        };

        // every signer
        let mut restored = vec![restore(key.signer_ids.clone(), 0)];
        assert_eq!(restored[0].get_key(), Some(&key));
        assert_eq!(Coordinator::load(&restored[0].save()), restored[0]);
        run_sign(&mut restored, &mut signers, MSG, SignatureType::Frost);

        // a key made before 15.0.0, whose proofs do not verify for its round
        let mut old_key = key.clone();
        for comm in old_key.party_polynomials.values_mut() {
            comm.id.proof.s += Scalar::from(1);
            assert!(!comm.verify(&key.dkg_id.to_be_bytes()));
        }
        let old: Coordinator = restore_key(&config, old_key, 1).unwrap();
        run_sign(&mut [old], &mut signers, MSG, SignatureType::Frost);

        // all but one: its nonce is refused, and the others sign
        let excluded = 4;
        let mut signer_ids = key.signer_ids.clone();
        signer_ids.remove(&excluded);
        let mut restored = vec![restore(signer_ids.clone(), 2)];
        let start = restored[0]
            .start_signing_round(MSG, SignatureType::Frost, None)
            .unwrap();
        let (outbound, _) = feedback_messages(&mut restored, &mut signers, &[start]);
        let [Packet {
            msg: Message::SignatureShareRequest(request),
            ..
        }] = outbound.as_slice()
        else {
            panic!("expected one SignatureShareRequest, got {outbound:?}");
        };
        assert!(request
            .nonce_responses
            .iter()
            .all(|nr| signer_ids.contains(&nr.signer_id)));
        let (_, results) = feedback_messages(&mut restored, &mut signers, &outbound);
        let [OperationResult::Sign(signature)] = results.as_slice() else {
            panic!("expected one Sign result, got {results:?}");
        };
        assert!(signature.verify(&key.aggregate_public_key, MSG));

        // the key given is checked
        let new = |apk, polys, ids| KeyState::new(&config, key.dkg_id, apk, polys, ids);
        // a commitment must name the party it is given for
        let mut misnamed = polys.clone();
        misnamed[0].1.id.id += Scalar::from(1);
        assert!(matches!(
            new(key.aggregate_public_key, misnamed, key.signer_ids.clone()),
            Err(Error::Aggregator(AggregatorError::BadPolyCommitments(_)))
        ));
        // no party may repeat; the sum is made to match, so that only the repeat is wrong
        let mut repeated = polys.clone();
        repeated.push(polys[0].clone());
        assert!(matches!(
            new(
                key.aggregate_public_key + polys[0].1.poly[0],
                repeated,
                key.signer_ids.clone()
            ),
            Err(Error::DuplicatePartyId)
        ));
        let mut short = polys.clone();
        short[0].1.poly.pop();
        assert!(matches!(
            new(key.aggregate_public_key, short, key.signer_ids.clone()),
            Err(Error::Aggregator(AggregatorError::BadPolyCommitments(_)))
        ));
        assert!(matches!(
            new(
                key.aggregate_public_key + G,
                polys.clone(),
                key.signer_ids.clone()
            ),
            Err(Error::AggregateKeyPolynomialMismatch(..))
        ));
        let mut unknown = key.signer_ids.clone();
        unknown.insert(config.num_signers);
        assert!(matches!(
            new(key.aggregate_public_key, polys.clone(), unknown),
            Err(Error::UnknownSigner(_))
        ));
    }

    /// A signer that sends too few or too many nonces is left out when the nonces are gathered,
    /// and the others sign without it
    pub fn wrong_nonce_count_excludes_the_signer<
        Coordinator: CoordinatorTrait,
        SignerType: SignerTrait,
    >() {
        type Tamper = fn(&mut Vec<crate::common::PublicNonce>);
        let tampers: [(&str, Tamper); 3] = [
            ("no nonces", |nonces| nonces.clear()),
            ("one too few", |nonces| {
                nonces.pop();
            }),
            ("one too many", |nonces| nonces.push(nonces[0].clone())),
        ];
        for (name, tamper) in tampers {
            // four of the five signers are enough
            let (mut coordinators, mut signers) = run_dkg::<Coordinator, SignerType>(5, 2);
            let coordinator = &mut coordinators[0];
            let start = coordinator
                .start_signing_round(MSG, SignatureType::Frost, None)
                .unwrap();
            let mut share_requests = vec![];
            for mut response in ask_signers(&mut signers, &start) {
                let Message::NonceResponse(nonce_response) = &mut response.msg else {
                    panic!("expected NonceResponse, got {:?}", response.msg);
                };
                let is_bad = nonce_response.signer_id == 0;
                let before = coordinator.save();
                if is_bad {
                    tamper(&mut nonce_response.nonces);
                }
                share_requests.extend(coordinator.process(&response).unwrap().0);
                assert_eq!(coordinator.save() == before, is_bad, "{name}");
            }
            let [Packet {
                msg: Message::SignatureShareRequest(request),
                ..
            }] = share_requests.as_slice()
            else {
                panic!("{name}: expected one SignatureShareRequest, got {share_requests:?}");
            };
            assert!(request.nonce_responses.iter().all(|nr| nr.signer_id != 0));

            let mut results = vec![];
            for share in ask_signers(&mut signers, &share_requests[0]) {
                results.extend(coordinator.process(&share).unwrap().1);
            }
            assert!(
                matches!(results.as_slice(), [OperationResult::Sign(_)]),
                "{name}: {results:?}"
            );
        }
    }

    /// The DKG messages that signers ignore and that the coordinators must refuse as well.  Each
    /// changes what a signer sends; the flag says whether it is a `DkgPublicShares`.
    pub type ShareTamper = fn(&mut Message);
    pub const REFUSED_SHARES: [(&str, bool, ShareTamper); 3] = [
        ("bad kex_proof", true, |msg| {
            if let Message::DkgPublicShares(shares) = msg {
                shares.kex_proof.s += Scalar::from(1);
            }
        }),
        ("private shares for another signer's party", false, |msg| {
            if let Message::DkgPrivateShares(shares) = msg {
                // party 3 is a key of signer 1 in v1, and signer 3 in v2
                let (_, extra) = shares.shares[0].clone();
                shares.shares.push((3, extra));
            }
        }),
        ("private shares for a party twice", false, |msg| {
            if let Message::DkgPrivateShares(shares) = msg {
                shares.shares.push(shares.shares[0].clone());
            }
        }),
    ];

    /// Run a DKG round in which signer 0 sends the changed messages, until nothing more is sent
    pub fn drive_with_tamper<Coordinator: CoordinatorTrait, SignerType: SignerTrait>(
        coordinators: &mut [Coordinator],
        signers: &mut [Signer<SignerType>],
        messages: &[Packet],
        tamper: ShareTamper,
    ) -> Vec<OperationResult> {
        drive(coordinators, signers, messages, |signer, mut packets| {
            if signer.signer_id == 0 {
                packets
                    .iter_mut()
                    .for_each(|packet| tamper(&mut packet.msg));
            }
            packets
        })
    }

    /// The `DkgEndBegin` of an earlier round, delivered to every signer just before that of the
    /// round in progress, is ignored: the round completes and its key signs
    pub fn old_dkg_end_begin_does_not_end_a_later_round<
        Coordinator: CoordinatorTrait,
        SignerType: SignerTrait,
    >() {
        let (mut coordinators, mut signers) = setup::<Coordinator, SignerType>(4, 2);
        let mut first_end_begin: Option<Packet> = None;
        for _ in 0..2 {
            let mut pending = vec![coordinators[0].start_dkg_round(None).unwrap()];
            let mut results = vec![];
            while !pending.is_empty() && results.is_empty() {
                let is_end_begin = |packet: &&Packet| matches!(packet.msg, Message::DkgEndBegin(_));
                if let Some(end_begin) = pending.iter().find(is_end_begin) {
                    if let Some(old) = &first_end_begin {
                        let before = signers.clone();
                        assert!(ask_signers(&mut signers, old).is_empty());
                        assert!(signers == before);
                    } else {
                        first_end_begin = Some(end_begin.clone());
                    }
                }
                (pending, results) = feedback_messages(&mut coordinators, &mut signers, &pending);
            }
            assert!(
                matches!(results.as_slice(), [OperationResult::Dkg(_)]),
                "{results:?}"
            );
        }
        assert!(first_end_begin.is_some());
        run_sign(&mut coordinators, &mut signers, MSG, SignatureType::Frost);
    }

    /// Send `request` to every signer and return their replies
    fn ask_signers<SignerType: SignerTrait>(
        signers: &mut [Signer<SignerType>],
        request: &Packet,
    ) -> Vec<Packet> {
        let mut rng = OsRng;
        signers
            .iter_mut()
            .flat_map(|signer| {
                signer
                    .process_inbound_messages(std::slice::from_ref(request), &mut rng)
                    .unwrap()
            })
            .collect()
    }

    /// A signing request that arrives twice, with nobody attacking, does not spoil the signing
    /// round: the signer keeps the nonces it sent
    pub fn duplicate_request_keeps_the_nonces<
        Coordinator: CoordinatorTrait,
        SignerType: SignerTrait,
    >() {
        let (mut coordinators, mut signers) = run_dkg::<Coordinator, SignerType>(4, 2);
        let coordinator = &mut coordinators[0];
        let request = coordinator
            .start_signing_round(MSG, SignatureType::Frost, None)
            .unwrap();
        let responses = ask_signers(&mut signers, &request);
        assert_eq!(responses.len(), signers.len());
        let before = signers.clone();
        assert!(ask_signers(&mut signers, &request).is_empty());
        assert_eq!(signers, before);

        let mut share_requests = vec![];
        for response in &responses {
            share_requests.extend(coordinator.process(response).unwrap().0);
        }
        let mut results = vec![];
        for share in ask_signers(&mut signers, &share_requests[0]) {
            results.extend(coordinator.process(&share).unwrap().1);
        }
        assert!(
            matches!(results.as_slice(), [OperationResult::Sign(_)]),
            "{results:?}"
        );
    }

    /// Signing rounds under a key only go up, by `sign_id` and then `sign_iter_id`, on signers and
    /// coordinators, also after a restart; and an operator can lower a signer's count
    pub fn sign_ids_strictly_increase<Coordinator: CoordinatorTrait, SignerType: SignerTrait>() {
        let mut rng = OsRng;
        let (mut coordinators, mut signers) = run_dkg::<Coordinator, SignerType>(4, 2);
        let key_dkg_id = coordinators[0].get_key().unwrap().dkg_id;
        let private_key = coordinators[0].get_config().message_private_key;
        let request = |dkg_id, sign_id, sign_iter_id| {
            let msg = Message::NonceRequest(NonceRequest {
                dkg_id,
                sign_id,
                sign_iter_id,
                message: MSG.to_vec(),
                signature_type: SignatureType::Frost,
            });
            Packet {
                version: WIRE_VERSION,
                sig: msg.sign(&private_key).unwrap(),
                msg,
            }
        };
        let steps = [
            ((5, 1), true),
            ((5, 1), false),
            ((5, 0), false),
            ((4, 9), false),
            ((5, 2), true),
            ((5, 1), false),
            ((6, 0), true),
            ((5, 3), false),
        ];

        let mut signer = signers[0].clone();
        assert_eq!(signer.last_sign_round, None);
        for ((sign_id, sign_iter_id), new) in steps {
            signer = Signer::load(&signer.save()).unwrap();
            let before = signer.clone();
            let out = signer
                .process(&request(key_dkg_id, sign_id, sign_iter_id), &mut rng)
                .unwrap();
            assert_eq!(out.len(), usize::from(new), "({sign_id}, {sign_iter_id})");
            assert_eq!(signer != before, new, "({sign_id}, {sign_iter_id})");
        }
        // one very high request locks the key, until an operator steps in
        signer
            .process(&request(key_dkg_id, u64::MAX, u64::MAX), &mut rng)
            .unwrap();
        let next = request(key_dkg_id, 7, 1);
        assert!(signer.process(&next, &mut rng).unwrap().is_empty());
        signer.last_sign_round = Some(SignRound {
            sign_id: 6,
            sign_iter_id: 0,
        });
        assert_eq!(signer.process(&next, &mut rng).unwrap().len(), 1);

        // a coordinator that follows another one
        let mut follower = coordinators[1].clone();
        for ((sign_id, sign_iter_id), new) in steps {
            follower = Coordinator::load(&follower.save());
            let before = follower.save();
            // for a key it does not hold, no signing round is new
            let (out, _) = follower
                .process(&request(key_dkg_id + 1, sign_id + 100, sign_iter_id))
                .unwrap();
            assert!(out.is_none());
            assert_eq!(follower.save(), before);
            let (out, _) = follower
                .process(&request(key_dkg_id, sign_id, sign_iter_id))
                .unwrap();
            assert_eq!(out.is_some(), new, "({sign_id}, {sign_iter_id})");
            if let Some(out) = out {
                let Message::NonceRequest(sent) = out.msg else {
                    panic!("expected NonceRequest, got {:?}", out.msg);
                };
                assert_eq!(
                    (sent.sign_id, sent.sign_iter_id),
                    (sign_id, sign_iter_id),
                    "it follows the round it was asked to"
                );
                follower.reset();
            } else {
                assert_eq!(follower.save(), before);
            }
        }

        // and one that starts them
        let leader = &mut coordinators[0];
        leader
            .start_signing_round(MSG, SignatureType::Frost, Some(20))
            .unwrap();
        leader.reset();
        let before = leader.save();
        for sign_id in [0, 19, 20] {
            assert!(matches!(
                leader.start_signing_round(MSG, SignatureType::Frost, Some(sign_id)),
                Err(Error::StaleSignId(got, 20)) if got == sign_id
            ));
            assert_eq!(leader.save(), before);
        }
        leader
            .start_signing_round(MSG, SignatureType::Frost, Some(u64::MAX))
            .unwrap();
        leader.reset();
        assert!(matches!(
            leader.start_signing_round(MSG, SignatureType::Frost, None),
            Err(Error::SignIdOverflow)
        ));
        signers.clear();
    }

    /// A refused `start_signing_round` leaves a DKG round in progress alone
    pub fn stale_sign_id_does_not_end_a_dkg_round<
        Coordinator: CoordinatorTrait,
        SignerType: SignerTrait,
    >() {
        let (mut coordinators, mut signers) = run_dkg::<Coordinator, SignerType>(4, 2);
        run_sign(&mut coordinators, &mut signers, MSG, SignatureType::Frost);
        coordinators[0].start_dkg_round(None).unwrap();
        let before = coordinators[0].save();
        assert!(coordinators[0]
            .start_signing_round(MSG, SignatureType::Frost, Some(1))
            .is_err());
        assert_eq!(coordinators[0].save(), before);
    }

    /// After a very high `sign_id`, the key signs again once the count is lowered on the signers
    /// and on the coordinators, and not before
    pub fn recovery_from_a_very_high_sign_id<
        Coordinator: CoordinatorTrait,
        SignerType: SignerTrait,
    >() {
        let (mut coordinators, mut signers) = run_dkg::<Coordinator, SignerType>(4, 2);
        let request = coordinators[0]
            .start_signing_round(MSG, SignatureType::Frost, Some(u64::MAX))
            .unwrap();
        ask_signers(&mut signers, &request);
        for signer in signers.iter_mut() {
            signer.last_sign_round = None;
        }
        coordinators[1].process(&request).unwrap();
        for coordinator in &mut coordinators[..2] {
            coordinator.reset();
            assert!(matches!(
                coordinator.start_signing_round(MSG, SignatureType::Frost, None),
                Err(Error::SignIdOverflow)
            ));
            let mut state = coordinator.save();
            state.current_sign_id = 0;
            state.current_sign_iter_id = 0;
            *coordinator = Coordinator::load(&state);
        }
        run_sign(&mut coordinators, &mut signers, MSG, SignatureType::Frost);
    }

    /// Signers that are given a key by hand, as an application does with one made before 16.0.0,
    /// sign under it and keep it through a DKG round that the coordinator does not complete.  If
    /// the application forgets `key_dkg_id`, the signer refuses the DKG round, which would
    /// otherwise destroy the key.
    pub fn signers_given_a_key<Coordinator: CoordinatorTrait, SignerType: SignerTrait>() {
        let mut rng = OsRng;
        let (coordinators, old) = run_dkg::<Coordinator, SignerType>(4, 2);
        // the key's round is well above the signers' own `dkg_id`, which starts at 0
        let mut key = coordinators[0].get_key().cloned().unwrap();
        key.dkg_id = 7;
        let mut coordinators: Vec<Coordinator> =
            vec![restore_key(&coordinators[0].get_config(), key.clone(), 0).unwrap()];
        let mut signers: Vec<Signer<SignerType>> = old
            .iter()
            .map(|old| {
                let mut signer = Signer::new(
                    old.threshold,
                    old.dkg_threshold,
                    old.total_signers,
                    old.total_keys,
                    old.signer_id,
                    old.signer.get_key_ids(),
                    old.network_private_key,
                    old.public_keys.clone(),
                    &mut rng,
                )
                .unwrap();
                signer.verify_packet_sigs = false;
                signer.signer = SignerType::load(&old.signer.save()).unwrap();
                signer
            })
            .collect();
        let shares: Vec<_> = signers.iter().map(held_key).collect();

        // `key_dkg_id` forgotten
        let start = coordinators[0].start_dkg_round(None).unwrap();
        for signer in signers.iter_mut() {
            let before = signer.clone();
            assert!(matches!(
                signer.process(&start, &mut rng),
                Err(SignerError::MissingKeyDkgId)
            ));
            assert_eq!(*signer, before);
            signer.key_dkg_id = Some(key.dkg_id);
        }
        coordinators[0].reset();

        // a DkgBegin that is not above the key's round is ignored
        for dkg_id in [1, key.dkg_id] {
            let old_start = Packet {
                version: WIRE_VERSION,
                sig: vec![],
                msg: Message::DkgBegin(DkgBegin {
                    dkg_id,
                    key_dkg_id: None,
                }),
            };
            assert!(ask_signers(&mut signers, &old_start).is_empty());
            assert!(signers.iter().all(|signer| !signer.state.is_dkg()));
        }

        run_sign(&mut coordinators, &mut signers, MSG, SignatureType::Frost);
        rekey_losing_a_dkg_end(&mut coordinators, &mut signers);
        for (signer, shares) in signers.iter().zip(&shares) {
            assert_eq!(signer.held_key_dkg_ids(), [signer.dkg_id, key.dkg_id]);
            assert_eq!(
                signer
                    .previous_key
                    .as_ref()
                    .unwrap()
                    .signer
                    .save()
                    .group_key,
                shares.0
            );
        }
        coordinators[0].reset();
        run_sign(&mut coordinators, &mut signers, MSG, SignatureType::Frost);
    }

    /// What the count of signing rounds does not cover: a request that a signer missed, and that
    /// is delivered while it is in a later DKG round, drops it from that round, once.  Its key is
    /// not affected.  The same goes for a coordinator that missed another one's request.
    pub fn missed_request_ends_a_later_round_once<
        Coordinator: CoordinatorTrait,
        SignerType: SignerTrait,
    >() {
        let (mut coordinators, mut signers) = run_dkg::<Coordinator, SignerType>(4, 2);
        let missed = coordinators[0]
            .start_signing_round(MSG, SignatureType::Frost, None)
            .unwrap();
        coordinators[0].reset();
        let shares = held_key(&signers[0]);
        for sent_again in [false, true] {
            let start = coordinators[0].start_dkg_round(None).unwrap();
            ask_signers(&mut signers, &start);
            assert!(signers[0].state.is_dkg());
            let replies = ask_signers(&mut signers[..1], &missed);
            assert_eq!(replies.is_empty(), sent_again);
            assert_eq!(signers[0].state.is_dkg(), sent_again);
            assert_eq!(held_key(&signers[0]), shares);
            coordinators[0].reset();
        }

        // a coordinator given the key and its last `sign_id` ignores the request
        let mut restored = with_installed_key(&coordinators[0]);
        restored.start_dkg_round(None).unwrap();
        let before = restored.save();
        let _ = restored.process(&missed);
        assert_eq!(restored.save(), before);

        // one that missed it does not
        let other = &mut coordinators[1];
        for sent_again in [false, true] {
            other.start_dkg_round(None).unwrap();
            let _ = other.process(&missed);
            assert_eq!(other.get_state().is_dkg(), sent_again);
            other.reset();
        }
        // and the key still signs
        run_sign(&mut coordinators, &mut signers, MSG, SignatureType::Frost);
    }

    /// Signing rounds are counted per key: the count moves with its key when a newer one is made
    /// and when the signer goes back to the older one, and a new key starts from nothing, so that
    /// any coordinator can start it at 1
    pub fn signing_rounds_are_counted_per_key<
        Coordinator: CoordinatorTrait,
        SignerType: SignerTrait,
    >() {
        let (mut coordinators, mut signers) = run_dkg::<Coordinator, SignerType>(4, 2);
        for _ in 0..3 {
            run_sign(&mut coordinators, &mut signers, MSG, SignatureType::Frost);
        }
        assert_eq!(coordinators[0].save().current_sign_id, 3);
        let sign_id = |round: &Option<SignRound>| round.map(|round| round.sign_id);

        // a round that only the signers complete
        rekey_losing_a_dkg_end(&mut coordinators, &mut signers);
        assert_eq!(coordinators[0].save().current_sign_id, 3);
        for signer in &signers {
            assert_eq!(signer.last_sign_round, None);
            let previous = signer.previous_key.as_ref().unwrap();
            assert_eq!(sign_id(&previous.last_sign_round), Some(3));
            assert_eq!(Signer::<SignerType>::load(&signer.save()).unwrap(), *signer);
        }
        // signing under the older key goes on from there
        coordinators.iter_mut().for_each(|c| c.reset());
        run_sign(&mut coordinators, &mut signers, MSG, SignatureType::Frost);
        for signer in &signers {
            let previous = signer.previous_key.as_ref().unwrap();
            assert_eq!(sign_id(&previous.last_sign_round), Some(4));
            assert_eq!(signer.last_sign_round, None);
        }

        // the next round names the older key, so the signers go back to it
        let start = coordinators[0].start_dkg_round(None).unwrap();
        ask_signers(&mut signers, &start);
        for signer in &signers {
            assert!(signer.previous_key.is_none());
            assert_eq!(sign_id(&signer.last_sign_round), Some(4));
        }
        coordinators[0].reset();

        // a new key starts from nothing, on every component
        rekey(&mut coordinators, &mut signers);
        for coordinator in &coordinators {
            let state = coordinator.save();
            assert_eq!((state.current_sign_id, state.current_sign_iter_id), (0, 0));
        }
        for signer in &signers {
            assert_eq!(signer.last_sign_round, None);
        }
        let mut replacement = [with_installed_key(&coordinators[0])];
        run_sign(&mut replacement, &mut signers, MSG, SignatureType::Frost);
        for signer in &signers {
            assert_eq!(sign_id(&signer.last_sign_round), Some(1));
        }
    }

    /// A new signer, with no key and no count of signing rounds, comes online and goes straight
    /// into a DKG round with signers that have both, and then signs
    pub fn new_signer_joins_a_dkg_round<Coordinator: CoordinatorTrait, SignerType: SignerTrait>() {
        let (mut coordinators, mut signers) = run_dkg::<Coordinator, SignerType>(4, 2);
        for _ in 0..3 {
            run_sign(&mut coordinators, &mut signers, MSG, SignatureType::Frost);
        }

        let old = &signers[0];
        let mut key_ids: Vec<u32> = old.public_keys.signer_key_ids[&old.signer_id]
            .iter()
            .copied()
            .collect();
        key_ids.sort();
        let mut new = Signer::<SignerType>::new(
            old.threshold,
            old.dkg_threshold,
            old.total_signers,
            old.total_keys,
            old.signer_id,
            key_ids,
            old.network_private_key,
            old.public_keys.clone(),
            &mut OsRng,
        )
        .unwrap();
        new.verify_packet_sigs = old.verify_packet_sigs;
        new.coordinator_public_key = old.coordinator_public_key;
        assert!(new.held_key_dkg_ids().is_empty());
        signers[0] = new;

        let key = rekey(&mut coordinators, &mut signers);
        assert_eq!(signers[0].held_key_dkg_ids(), [key.dkg_id]);
        // every signer is needed, the new one included
        let request = coordinators[0]
            .start_signing_round(MSG, SignatureType::Frost, None)
            .unwrap();
        assert_eq!(ask_signers(&mut signers, &request).len(), signers.len());
        coordinators[0].reset();
        run_sign(&mut coordinators, &mut signers, MSG, SignatureType::Frost);
    }

    /// A signature share for another key, signing round or iteration is ignored: it does not end
    /// the round, nor take the place of the signer's real share
    pub fn shares_for_another_round_are_ignored<
        Coordinator: CoordinatorTrait,
        SignerType: SignerTrait,
    >() {
        let (mut coordinators, mut signers) = run_dkg::<Coordinator, SignerType>(4, 2);
        let coordinator = &mut coordinators[0];
        let request = coordinator
            .start_signing_round(MSG, SignatureType::Frost, None)
            .unwrap();
        let mut share_requests = vec![];
        for response in ask_signers(&mut signers, &request) {
            share_requests.extend(coordinator.process(&response).unwrap().0);
        }
        let changes: [fn(&mut SignatureShareResponse); 3] = [
            |share| share.dkg_id += 1,
            |share| share.sign_id += 1,
            |share| share.sign_iter_id += 1,
        ];
        let mut results = vec![];
        for share in ask_signers(&mut signers, &share_requests[0]) {
            let Message::SignatureShareResponse(response) = &share.msg else {
                panic!("expected SignatureShareResponse, got {:?}", share.msg);
            };
            let before = coordinator.save();
            for change in changes {
                let mut other = response.clone();
                change(&mut other);
                let (out, result) = coordinator
                    .process(&Packet {
                        version: WIRE_VERSION,
                        sig: vec![],
                        msg: Message::SignatureShareResponse(other),
                    })
                    .unwrap();
                assert!(out.is_none() && result.is_none(), "{result:?}");
                assert_eq!(coordinator.save(), before);
            }
            results.extend(coordinator.process(&share).unwrap().1);
        }
        assert!(
            matches!(results.as_slice(), [OperationResult::Sign(_)]),
            "{results:?}"
        );
    }

    /// Signers keep nothing of a DKG round they have left, through full rounds on every kind of
    /// coordinator: after a first key, after a second, and after a round that only the signers
    /// complete, which leaves them with two keys.  The key still signs each time.
    pub fn finished_round_leaves_signers_nothing<
        Coordinator: CoordinatorTrait,
        SignerType: SignerTrait,
    >() {
        fn check<SignerType: SignerTrait>(signers: &[Signer<SignerType>], when: &str) {
            for signer in signers {
                assert_eq!(signer.state, SignerState::Idle, "{when}");
                let restored = Signer::<SignerType>::load(&signer.save()).unwrap();
                for signer in [signer, &restored] {
                    assert_eq!(signer.dkg_round_leftovers(), Vec::<&str>::new(), "{when}");
                    assert!(signer.decrypted_shares.is_empty(), "{when}");
                    assert!(signer.decryption_keys.is_empty(), "{when}");
                }
            }
        }

        let (mut coordinators, mut signers) = run_dkg::<Coordinator, SignerType>(4, 2);
        check(&signers, "after the first round");
        run_sign(&mut coordinators, &mut signers, MSG, SignatureType::Frost);

        rekey(&mut coordinators, &mut signers);
        check(&signers, "after a second round");
        run_sign(&mut coordinators, &mut signers, MSG, SignatureType::Frost);

        rekey_losing_a_dkg_end(&mut coordinators, &mut signers);
        for signer in &signers {
            assert_eq!(signer.held_key_dkg_ids().len(), 2);
        }
        check(&signers, "with two keys");
        coordinators.iter_mut().for_each(|c| c.reset());
        run_sign(&mut coordinators, &mut signers, MSG, SignatureType::Frost);
    }
}
