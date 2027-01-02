use std::collections::BTreeMap;

use hashbrown::{HashMap, HashSet};
use thiserror::Error as ThisError;

use crate::{
    common::{validate_key_id, validate_signer_id, Signature},
    curve::{ecdsa, point::Point},
    errors::AggregatorError,
    net::{DkgFailure, NonceRequest, SignatureShareRequest},
    state_machine::coordinator::Error as CoordinatorError,
    state_machine::signer::{ConfigError, Error as SignerError},
    taproot::SchnorrProof,
};

/// A generic state machine
pub trait StateMachine<S, E> {
    /// Attempt to move the state machine to a new state
    fn move_to(&mut self, state: S) -> Result<(), E>;
    /// Check if the state machine can move to a new state
    fn can_move_to(&self, state: &S) -> Result<(), E>;
}

/// All possible state machine errors
#[derive(ThisError, Debug, Clone)]
#[allow(clippy::large_enum_variant)]
#[non_exhaustive]
pub enum Error {
    /// signer error
    #[error("signer error {0:?}")]
    Signer(#[from] SignerError),
    /// coordinator error
    #[error("coordinator error {0:?}")]
    Coordinator(#[from] CoordinatorError),
}

/// DKG errors
#[derive(ThisError, Debug, Clone)]
#[non_exhaustive]
pub enum DkgError {
    /// DKG public timeout
    #[error("DKG public timeout, waiting for {0:?}")]
    DkgPublicTimeout(Vec<u32>),
    /// DKG private timeout
    #[error("DKG private timeout, waiting for {0:?}")]
    DkgPrivateTimeout(Vec<u32>),
    /// DKG end timeout
    #[error("DKG end timeout, waiting for {0:?}")]
    DkgEndTimeout(Vec<u32>),
    /// Signers acknowledged a different set of DKG public shares than the coordinator accepted.
    /// The listed signers' views disagree with the coordinator's; this does not by itself identify
    /// which participant equivocated.
    ///
    /// The shape of the list is still diagnostic.  If every acknowledging signer is listed, the
    /// coordinator's own view is the odd one out: a signer sent its shares differently to the
    /// coordinator alone, or the coordinator's state is wrong.  If only some are listed, a signer
    /// sent different shares to those signers.
    #[error("DKG public shares digest mismatch from signers {0:?}")]
    DkgPublicSharesMismatch(Vec<u32>),
    /// Signers acknowledged a different set of DKG private shares than the coordinator accepted.
    /// As with public shares, the listed signers' views disagree with the coordinator's; this does
    /// not by itself identify which participant equivocated, and the shape of the list is
    /// diagnostic in the same way as for [`DkgError::DkgPublicSharesMismatch`].
    #[error("DKG private shares digest mismatch from signers {0:?}")]
    DkgPrivateSharesMismatch(Vec<u32>),
    /// The coordinator refused a signer's DKG public shares: a polynomial commitment failed
    /// verification, either because its degree was wrong or because its proof of knowledge of
    /// the constant term did not check out, or the message had a commitment for a party its sender
    /// doesn't own, or more than one commitment for a party.
    ///
    /// This names the sender, not necessarily a malicious party: the same error covers a buggy
    /// signer. It is reported rather than waited out because the FROST coordinator has no
    /// timeouts, so a refused message would otherwise leave the round waiting on that signer
    /// with only a log line to say why.
    #[error("DKG public shares from signer {0} were refused as invalid")]
    DkgPublicSharesInvalid(u32),
    /// The coordinator refused a signer's DKG private shares at receipt
    ///
    /// The private-share twin of `DkgPublicSharesInvalid`, reported for the same reason.
    #[error("DKG private shares from signer {0} were refused as invalid")]
    DkgPrivateSharesInvalid(u32),
    /// DKG end failure
    #[error("DKG end failure")]
    DkgEndFailure {
        /// failures reported by signers during DkgEnd
        reported_failures: HashMap<u32, DkgFailure>,
        /// signers who were discovered to be malicious during this DKG round
        malicious_signers: HashSet<u32>,
    },
}

/// Sign errors
#[derive(ThisError, Debug, Clone)]
#[allow(clippy::large_enum_variant)]
#[non_exhaustive]
pub enum SignError {
    /// Nonce timeout
    #[error("Nonce timeout, valid responses from {0:?}, signers {1:?} are malicious")]
    NonceTimeout(Vec<u32>, Vec<u32>),
    /// Too few keys are left to sign, because the signers listed are marked as malicious.
    ///
    /// The FIRE coordinator marks a signer that it was waiting for when a signing round timed out
    /// waiting for signature shares.  The signer may only have been slow or offline, or the
    /// coordinator was following a round that another one led.  It also marks a signer whose
    /// signature shares are not for its own key IDs and parties.  A signer stays marked, through
    /// later rounds and new keys, and its nonces are ignored, until the application clears it from
    /// `malicious_signer_ids` in a saved state of the coordinator and loads that.
    #[error("Insufficient signers, {0:?} are malicious")]
    InsufficientSigners(Vec<u32>),
    /// Signature aggregator error
    #[error("Signature aggregator error")]
    Aggregator(#[from] AggregatorError),
    /// Coordinator error
    #[error("Coordinator error")]
    Coordinator(#[from] CoordinatorError),
}

/// Result of a DKG or sign operation
#[derive(Debug, Clone)]
pub enum OperationResult {
    /// DKG succeeded with the wrapped public key
    Dkg(Point),
    /// Sign succeeded with the wrapped Signature
    Sign(Signature),
    /// Sign schnorr succeeded with the wrapped SchnorrProof
    SignSchnorr(SchnorrProof),
    /// Sign taproot succeeded with the wrapped SchnorrProof
    SignTaproot(SchnorrProof),
    /// DKG error
    DkgError(DkgError),
    /// Sign error
    SignError(SignError),
}

#[derive(Clone, Default, PartialEq, Eq)]
/// Map of signer_id and key_id to the relevant ecdsa public keys
pub struct PublicKeys {
    /// signer_id -> public key
    pub signers: HashMap<u32, ecdsa::PublicKey>,
    /// key_id -> public key
    pub key_ids: HashMap<u32, ecdsa::PublicKey>,
    /// map of signer_id to controlled key_ids
    pub signer_key_ids: HashMap<u32, HashSet<u32>>,
}

impl PublicKeys {
    /// Check that all of the signer_ids and key_ids are valid
    pub fn validate(&self, num_signers: u32, num_keys: u32) -> Result<(), SignerError> {
        for (signer_id, _key) in &self.signers {
            if !validate_signer_id(*signer_id, num_signers) {
                return Err(SignerError::Config(ConfigError::InvalidSignerId(
                    *signer_id,
                )));
            }
        }

        for (key_id, _key) in &self.key_ids {
            if !validate_key_id(*key_id, num_keys) {
                return Err(SignerError::Config(ConfigError::InvalidKeyId(*key_id)));
            }
        }

        for (signer_id, key_ids) in &self.signer_key_ids {
            if !validate_signer_id(*signer_id, num_signers) {
                return Err(SignerError::Config(ConfigError::InvalidSignerId(
                    *signer_id,
                )));
            }

            for key_id in key_ids {
                if !validate_key_id(*key_id, num_keys) {
                    return Err(SignerError::Config(ConfigError::InvalidKeyId(*key_id)));
                }
            }
        }

        Ok(())
    }
}

impl std::fmt::Debug for PublicKeys {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("PublicKeys")
            .field("signers", &BTreeMap::from_iter(self.signers.iter()))
            .field("key_ids", &BTreeMap::from_iter(self.key_ids.iter()))
            .finish()
    }
}

/// State machines for the FROST and FIRE coordinators
pub mod coordinator;

/// State machine for signers
pub mod signer;

/// A signing round under one key: the `sign_id`, then the iteration of that round.  Later rounds
/// compare greater.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct SignRound {
    // `Ord` is derived, so the order of these fields is the order they are compared in
    /// Signing round ID
    pub sign_id: u64,
    /// Signing round iteration ID
    pub sign_iter_id: u64,
}

impl From<&NonceRequest> for SignRound {
    fn from(request: &NonceRequest) -> Self {
        Self {
            sign_id: request.sign_id,
            sign_iter_id: request.sign_iter_id,
        }
    }
}

impl From<&SignatureShareRequest> for SignRound {
    fn from(request: &SignatureShareRequest) -> Self {
        Self {
            sign_id: request.sign_id,
            sign_iter_id: request.sign_iter_id,
        }
    }
}
