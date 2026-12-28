use crate::{
    common::{PolyCommitment, Signature, SignatureShare},
    curve::{
        ecdsa,
        point::{Error as PointError, Point},
        scalar::Scalar,
    },
    errors::AggregatorError,
    net::{DkgEnd, DkgPrivateShares, DkgPublicShares, NonceResponse, Packet, SignatureType},
    state_machine::{DkgFailure, OperationResult, PublicKeys, StateMachine},
    taproot::SchnorrProof,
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

#[derive(thiserror::Error, Clone, Debug)]
#[allow(clippy::large_enum_variant)]
/// The error type for the coordinator
pub enum Error {
    /// A bad state change was made
    #[error("Bad State Change: {0}")]
    BadStateChange(String),
    /// A bad dkg_id in received message
    #[error("Bad dkg_id: got {0} expected {1}")]
    BadDkgId(u64, u64),
    /// A bad sign_id in received message
    #[error("Bad sign_id: got {0} expected {1}")]
    BadSignId(u64, u64),
    /// A bad sign_iter_id in received message
    #[error("Bad sign_iter_id: got {0} expected {1}")]
    BadSignIterId(u64, u64),
    /// A malicious signer sent the received message
    #[error("Malicious signer {0}")]
    MaliciousSigner(u32),
    /// Signers acknowledged a different set of DKG public shares than the coordinator accepted
    #[error("DKG public shares digest mismatch from signers {0:?}")]
    DkgPublicSharesMismatch(Vec<u32>),
    #[error("DKG public shares from signer {0} were refused as invalid")]
    /// A signer's DKG public shares failed verification, or were for a party the signer doesn't
    /// own or for the same party twice, and were refused at receipt
    DkgPublicSharesInvalid(u32),
    /// Signers acknowledged a different set of DKG private shares than the coordinator accepted
    #[error("DKG private shares digest mismatch from signers {0:?}")]
    DkgPrivateSharesMismatch(Vec<u32>),
    /// SignatureAggregator error
    #[error("Aggregator: {0}")]
    Aggregator(AggregatorError),
    /// Schnorr proof failed to verify
    #[error("Schnorr Proof failed to verify")]
    SchnorrProofFailed,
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
    /// Bad key IDs for signer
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
    #[error("Missing coordinator public key")]
    /// Missing coordinator public key"
    MissingCoordinatorPublicKey,
    #[error("A packet had an invalid signature")]
    /// A packet had an invalid signature
    InvalidPacketSignature,
    #[error("No public shares for signer {0}")]
    /// No public shares for the signer who sent private shares
    NoPublicSharesForSigner(u32),
    #[error("A curve point error {0}")]
    /// A curve point error
    Point(#[from] PointError),
    #[error("integer conversion error")]
    /// An error during integer conversion operations
    TryFromInt(#[from] TryFromIntError),
}

impl From<AggregatorError> for Error {
    fn from(err: AggregatorError) -> Self {
        Error::Aggregator(err)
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

/// The saved state required to reconstruct a coordinator
#[derive(Default, Clone, Debug, PartialEq)]
pub struct SavedState {
    /// common config fields
    pub config: Config,
    /// current DKG round ID
    pub current_dkg_id: u64,
    /// current signing round ID
    pub current_sign_id: u64,
    /// current signing iteration ID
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
    /// the current view of a successful DKG's participants' commitments
    pub party_polynomials: HashMap<u32, PolyCommitment>,
    /// map of SignatureShare indexed by signer ID
    pub signature_shares: BTreeMap<u32, Vec<SignatureShare>>,
    /// map of SignRoundInfo indexed by message bytes
    pub message_nonces: BTreeMap<Vec<u8>, SignRoundInfo>,
    /// aggregate public key
    pub aggregate_public_key: Option<Point>,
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
    /// set of malicious signers during signing round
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

    /// Install a key made elsewhere, so that this coordinator can sign under it without having run
    /// the DKG.  `current_dkg_id` must also be the ID of the DKG round that made the key, or the
    /// signers will ignore the requests.
    ///
    /// The coordinator does not learn which signers took part in that DKG, so it does not refuse
    /// answers from one that did not; such a signer can make a signing round fail.
    fn set_key_and_party_polynomials(
        &mut self,
        aggregate_key: Point,
        party_polynomials: Vec<(u32, PolyCommitment)>,
    ) -> Result<(), Error>;

    /// Process any timeouts, and if none of them fire then process the passed packet
    /// If a timeout does fire, then the coordinator state has changed; this means the
    /// packet is now stale and must be dropped
    fn process(
        &mut self,
        packet: &Packet,
    ) -> Result<(Option<Packet>, Option<OperationResult>), Error>;

    /// Retrieve the aggregate public key
    fn get_aggregate_public_key(&self) -> Option<Point>;

    /// Set the aggregate public key
    fn set_aggregate_public_key(&mut self, aggregate_public_key: Option<Point>);

    /// Retrieve the current message bytes being signed
    fn get_message(&self) -> Vec<u8>;

    /// Retrieve the current state
    fn get_state(&self) -> State;

    /// Trigger a DKG round, with an optional `dkg_id`
    fn start_dkg_round(&mut self, dkg_id: Option<u64>) -> Result<Packet, Error>;

    /// Trigger a signing round
    fn start_signing_round(
        &mut self,
        message: &[u8],
        signature_type: SignatureType,
        sign_id: Option<u64>,
    ) -> Result<Packet, Error>;

    /// Reset internal state
    fn reset(&mut self);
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
    use std::{sync::Once, time::Duration};
    use tracing_subscriber::{fmt, prelude::*, EnvFilter};

    use crate::{
        common::{PolyCommitment, SignatureShare},
        compute,
        curve::{ecdsa, point::Point, point::G, scalar::Scalar},
        errors::AggregatorError,
        net::{DkgFailure, DkgStatus, Message, Packet, SignatureShareResponse, SignatureType},
        schnorr::{self, ID},
        state_machine::{
            coordinator::{Config, Coordinator as CoordinatorTrait, Error, State},
            signer::{Error as SignerError, Signer, State as SignerState},
            DkgError, Error as StateMachineError, OperationResult, PublicKeys, SignError,
            StateMachine,
        },
        traits::Signer as SignerTrait,
        util::create_rng,
        vss::VSS,
    };

    static INIT: Once = Once::new();

    pub fn new_coordinator<Coordinator: CoordinatorTrait>() {
        let mut rng = create_rng();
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
        let mut rng = create_rng();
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
        let mut rng = create_rng();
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

    /// A new coordinator that holds the key `other` holds, installed and not from a DKG of its own
    fn with_installed_key<Coordinator: CoordinatorTrait>(other: &Coordinator) -> Coordinator {
        let other = other.save();
        let mut state = Coordinator::new(other.config.clone()).save();
        state.current_dkg_id = other.current_dkg_id;
        let mut coordinator = Coordinator::load(&state);
        coordinator
            .set_key_and_party_polynomials(
                other.aggregate_public_key.unwrap(),
                other.party_polynomials.into_iter().collect(),
            )
            .unwrap();
        coordinator
    }

    /// A coordinator that is given its key must be able to sign under it
    pub fn installed_key_signs<Coordinator: CoordinatorTrait, SignerType: SignerTrait>() {
        let (coordinators, mut signers) = run_dkg::<Coordinator, SignerType>(5, 2);
        let mut fresh = [with_installed_key(&coordinators[0])];

        // One that still has the record of its own DKG round when a key is installed
        let mut installed_over = coordinators[1].clone();
        let state = installed_over.save();
        assert!(!state.dkg_end_messages.is_empty());
        installed_over
            .set_key_and_party_polynomials(
                state.aggregate_public_key.unwrap(),
                state.party_polynomials.into_iter().collect(),
            )
            .unwrap();
        assert!(
            installed_over.save().dkg_end_messages.is_empty(),
            "installing a key must clear the record of the round run before it"
        );

        // One that has run a DKG and then lost its polynomials, given its key back
        let mut reused = coordinators[1].clone();
        let state = reused.save();
        assert!(!state.dkg_end_messages.is_empty());
        reused.reset();
        reused
            .set_key_and_party_polynomials(
                state.aggregate_public_key.unwrap(),
                state.party_polynomials.into_iter().collect(),
            )
            .unwrap();
        let mut reused = [reused];

        for signature_type in [
            SignatureType::Frost,
            SignatureType::Schnorr,
            SignatureType::Taproot(None),
        ] {
            run_sign(&mut fresh, &mut signers, b"installed", signature_type);
            run_sign(&mut reused, &mut signers, b"installed", signature_type);
        }
    }

    /// The aggregate key outlives the polynomials it goes with when a DKG round starts and when
    /// the coordinator is reset.  Signing must be refused then: with no record of who has the key,
    /// or with another round's polynomials, it would accuse honest signers or return a signature
    /// that is not valid under the coordinator's own key.
    pub fn no_signing_without_polynomials<
        Coordinator: CoordinatorTrait,
        SignerType: SignerTrait,
    >() {
        let (coordinators, mut signers) = run_dkg::<Coordinator, SignerType>(5, 2);
        let refused = |coordinator: &mut Coordinator| {
            assert!(coordinator.get_aggregate_public_key().is_some());
            let result = coordinator.start_signing_round(b"no", SignatureType::Frost, None);
            assert!(
                matches!(result, Err(Error::MissingAggregatePublicKey)),
                "{result:?}"
            );
        };

        let mut reset = coordinators[0].clone();
        reset.reset();
        refused(&mut reset);

        // A second round, up to where the coordinator is waiting for the signers to finish it
        let mut rekeying = [with_installed_key(&coordinators[0])];
        let mut pending = vec![rekeying[0].start_dkg_round(None).unwrap()];
        for _ in 0..4 {
            (pending, _) = feedback_messages(&mut rekeying, &mut signers, &pending);
        }
        assert!(matches!(pending[0].msg, Message::DkgEndBegin(_)));
        assert_eq!(rekeying[0].get_state(), State::DkgEndGather);
        refused(&mut rekeying[0]);

        // Which does not disturb the round
        let (_, results) = feedback_messages(&mut rekeying, &mut signers, &pending);
        assert!(
            matches!(results.as_slice(), [OperationResult::Dkg(_)]),
            "{results:?}"
        );
        run_sign(&mut rekeying, &mut signers, b"yes", SignatureType::Frost);
    }

    /// The aggregator indexes polynomials up to the threshold, so one of any other length must
    /// be refused when the key is installed, and a short one not found by a panic when it signs
    pub fn installed_polynomials_are_checked<
        Coordinator: CoordinatorTrait,
        SignerType: SignerTrait,
    >() {
        let (coordinators, _) = run_dkg::<Coordinator, SignerType>(5, 2);
        let state = coordinators[0].save();
        let key = state.aggregate_public_key.unwrap();
        let mut coordinator = Coordinator::new(state.config.clone());

        let threshold = state.config.threshold as usize;
        for len in [0, 1, threshold - 1, threshold + 1] {
            let mut polys: Vec<_> = state.party_polynomials.clone().into_iter().collect();
            let bad_id = compute::id(polys[0].0);
            polys[0].1.poly.resize(len, G);
            let result = coordinator.set_key_and_party_polynomials(key, polys);
            assert!(
                matches!(&result, Err(Error::Aggregator(AggregatorError::BadPolyCommitments(ids))) if *ids == [bad_id]),
                "{len} coefficients: {result:?}"
            );
            assert!(coordinator.get_aggregate_public_key().is_none());
        }
    }

    pub fn start_signing_round<Coordinator: CoordinatorTrait>(sign_id: Option<u64>) {
        let mut rng = create_rng();
        let config = Config::new(10, 40, 28, Scalar::random(&mut rng));
        let mut coordinator = Coordinator::new(config);

        let poly: Vec<Point> = (0..28).map(|_| Scalar::random(&mut rng) * G).collect();
        let id = schnorr::ID::new(&Scalar::from(1), &Scalar::random(&mut rng), &[], &mut rng);
        coordinator
            .set_key_and_party_polynomials(poly[0], vec![(1, PolyCommitment { id, poly })])
            .unwrap();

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
        setup_with_timeouts::<Coordinator, SignerType>(
            num_signers,
            keys_per_signer,
            None,
            None,
            None,
            None,
            None,
            false,
        )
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
        setup_with_timeouts::<Coordinator, SignerType>(
            num_signers,
            keys_per_signer,
            None,
            None,
            None,
            None,
            None,
            true,
        )
    }

    // Eight positional parameters, five of them bare Option<Duration>. The
    // right fix is to group the timeouts into a struct, but that churns an
    // exported harness signature for its own reasons, so it is left as a
    // follow-up rather than bundled in here.
    #[allow(clippy::too_many_arguments)]
    pub fn setup_with_timeouts<Coordinator: CoordinatorTrait, SignerType: SignerTrait>(
        num_signers: u32,
        keys_per_signer: u32,
        dkg_public_timeout: Option<Duration>,
        dkg_private_timeout: Option<Duration>,
        dkg_end_timeout: Option<Duration>,
        nonce_timeout: Option<Duration>,
        sign_timeout: Option<Duration>,
        verify_packet_sigs: bool,
    ) -> (Vec<Coordinator>, Vec<Signer<SignerType>>) {
        INIT.call_once(|| {
            tracing_subscriber::registry()
                .with(fmt::layer())
                .with(EnvFilter::from_default_env())
                .init();
        });

        let mut rng = create_rng();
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
                let mut config = Config::with_timeouts(
                    num_signers,
                    num_keys,
                    threshold,
                    dkg_threshold,
                    private_key,
                    dkg_public_timeout,
                    dkg_private_timeout,
                    dkg_end_timeout,
                    nonce_timeout,
                    sign_timeout,
                    public_keys.clone(),
                );
                config.verify_packet_sigs = verify_packet_sigs;
                Coordinator::new(config)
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
        let mut rng = create_rng();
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

    /// What is left of the GHSA-whwx-jj37-4gg5 reproduction.
    ///
    /// Until #269 this test reached `aggregator.init` with a malformed commitment, and panicked on
    /// a tree without the check at receipt. Since #269 the coordinator refuses to sign once a
    /// re-keying round has cleared the key's polynomials, so the test now pins that refusal, and
    /// that the held key is left alone. It becomes a reproduction again when #249 keeps the
    /// polynomials across a failed round. It must then be checked again with the check at receipt
    /// disabled.
    ///
    /// The 15.0.1 test guards the cache: a malformed commitment never enters
    /// `party_polynomials`. Its "no panic" assertion, however, passed for the wrong reason with
    /// stock signers, because they gate signing on `dkg_completed` and the round stalled before
    /// `aggregator.init` was reached. Two preconditions have to be written as code for the
    /// assertion to mean anything, and both are in [`held_key_fixture`] and used here:
    ///
    /// - the coordinator must hold a key **without** having run a DKG on this object. Until #267
    ///   a second round stalled at `DkgPrivateGather` otherwise ([`HeldKey::RestoredWithKey`]);
    /// - the signers must be reloaded after the failed round, or `dkg_completed` keeps them from
    ///   answering the nonce request.
    ///
    /// The mutator also re-proves the kex over the modified commitments. Without that the
    /// signers reject on `kex_verify` and the test exercises packet validation instead of the
    /// path under test.
    ///
    /// Returns whether a signature actually completed. That is `false` on today's `main`, and
    /// signing cannot complete until #249 keeps the held key's polynomials. Returned rather than
    /// asserted so that work has a line to change instead of a comment to find, and not
    /// asserted as `false` because that would pin behaviour that issue is about to correct.
    #[must_use]
    pub fn held_key_survives_a_malformed_rekey<
        Coordinator: CoordinatorTrait,
        SignerType: SignerTrait,
    >() -> bool {
        let fixture = held_key_fixture::<Coordinator, SignerType>(4, 2, HeldKey::RestoredWithKey);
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
                        let mut rng = create_rng();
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

        // Undo the `dkg_completed` gate the new DkgBegin set, which is what an application that
        // checkpoints signer state and rolls back after a failed re-key would do.
        let mut signers: Vec<Signer<SignerType>> = fixture
            .signer_saves
            .iter()
            .map(|s| Signer::<SignerType>::load(s))
            .collect();

        // The key is unchanged by the failed round. What is asserted below is that asking to
        // sign under it does not panic by indexing a malformed commitment; whether a signature
        // completes is a separate question, answered by the returned bool.
        assert_eq!(
            coordinators[0].get_aggregate_public_key(),
            Some(fixture.key),
            "a failed re-keying must leave the held key alone"
        );

        let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let request =
                coordinators[0].start_signing_round(b"held key", SignatureType::Frost, None)?;
            let mut pending = vec![request];
            for _ in 0..12 {
                if pending.is_empty() {
                    break;
                }
                let (next, results) = feedback_messages(&mut coordinators, &mut signers, &pending);
                if results
                    .iter()
                    .any(|r| matches!(r, OperationResult::Sign(_)))
                {
                    return Ok(true);
                }
                pending = next;
            }
            Ok::<bool, Error>(false)
        }));

        match outcome {
            Err(_) => panic!("signing under the held key panicked after a failed re-keying"),
            Ok(Ok(signed)) => signed,
            // The re-keying round cleared the held key's polynomials when it started, so signing
            // is refused until #249 keeps them.
            Ok(Err(Error::MissingAggregatePublicKey)) => false,
            Ok(Err(e)) => panic!("signing failed with {e:?}"),
        }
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
    ///
    /// `signer_saves` is returned deliberately. Signers gate signing on `dkg_completed`, which
    /// `Signer::reset` clears when a new `DkgBegin` arrives and only a *successful* `dkg_ended`
    /// restores. A test that fails a re-keying round and then signs under the held key must
    /// reload the signers from these saves at that point, or the round stalls at nonce gathering
    /// and any "no panic" assertion passes without reaching the code it names.
    ///
    /// Reloading also **discards any key state a signer installed during the failed round**, so
    /// a test built on this fixture is blind to signer-side key divergence: the case where a
    /// round fails at the coordinator after some signers succeeded locally, and the signers move
    /// to the new key while the coordinator keeps the old one. Covering that needs a fixture
    /// that does not reload, or one that retains both keys.
    pub struct HeldKeyFixture<Coordinator: CoordinatorTrait, SignerType: SignerTrait> {
        /// coordinators holding the key
        pub coordinators: Vec<Coordinator>,
        /// signers holding their shares of it
        pub signers: Vec<Signer<SignerType>>,
        /// the aggregate public key they hold
        pub key: Point,
        /// signer state saved immediately after the successful round
        pub signer_saves: Vec<crate::state_machine::signer::SavedState>,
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
        let signer_saves: Vec<_> = signers.iter().map(|s| s.save()).collect();

        let coordinators = match held {
            HeldKey::RanTheRound => coordinators,
            HeldKey::RestoredWithKey => coordinators
                .iter()
                .map(|old| {
                    let polys: Vec<(u32, crate::common::PolyCommitment)> =
                        old.save().party_polynomials.into_iter().collect();
                    let mut fresh = Coordinator::new(old.get_config());
                    fresh
                        .set_key_and_party_polynomials(key, polys)
                        .expect("a fresh coordinator must accept the key it is handed");
                    fresh
                })
                .collect(),
        };

        HeldKeyFixture {
            coordinators,
            signers,
            key,
            signer_saves,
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
            .map(|s| Signer::<SignerType>::load(&s.save()))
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
            .map(|s| Signer::<SignerType>::load(&s.save()))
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

        // clear the polynomials before persisting
        for signer in &mut signers {
            signer.signer.clear_polys();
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
            .map(|s| Signer::<SignerType>::load(&s.save()))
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
            .map(|s| Signer::<SignerType>::load(&s.save()))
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

        // clear the polynomials before persisting
        for signer in &mut signers {
            signer.signer.clear_polys();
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
            .map(|s| Signer::<SignerType>::load(&s.save()))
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
        let mut rng = create_rng();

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
        let mut rng = create_rng();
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

    use crate::btc::UnsignedTx;

    use bitcoin::{
        blockdata::script::Builder,
        opcodes::all::*,
        secp256k1::{Secp256k1, XOnlyPublicKey},
        taproot::{self, LeafVersion, TaprootBuilder},
        TapSighashType, Witness,
    };

    /// Create a taproot transaction with key and script spends, then sign/verify each spend path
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
        let mut rng = create_rng();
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

    /// Signers must not send private shares when the coordinator's `DkgPrivateBegin` echoes a
    /// public shares digest that differs from their own, e.g. a coordinator that skipped the ack
    /// comparison or is equivocating.
    pub fn private_begin_digest_mismatch<Coordinator: CoordinatorTrait, SignerType: SignerTrait>(
        num_signers: u32,
        keys_per_signer: u32,
    ) {
        let (mut coordinators, mut signers) =
            setup::<Coordinator, SignerType>(num_signers, keys_per_signer);
        let mut rng = create_rng();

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
        let mut rng = create_rng();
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
        let mut rng = create_rng();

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
        let mut rng = create_rng();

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
        let mut rng = create_rng();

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

        // A dropped nonce keeps the key IDs equal to the configuration, so only the crash-site
        // guard stops it.  Reaching the end of this loop is the assertion.
        let mut dropped = request.clone();
        let Message::SignatureShareRequest(ref mut msg) = dropped.msg else {
            unreachable!();
        };
        msg.nonce_responses[1].nonces.pop();
        for signer in &signers {
            let mut signer = signer.clone();
            let _ = signer.process(&dropped, &mut rng);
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
}
