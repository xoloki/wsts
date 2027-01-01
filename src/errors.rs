use aes_gcm::Error as AesGcmError;
use core::num::TryFromIntError;
use elliptic_curve::Error as EllipticCurveError;
use serde::{Deserialize, Serialize};
use thiserror::Error;

use crate::curve::{point::Error as PointError, scalar::Scalar};

#[derive(Error, Debug, Clone, Serialize, Deserialize, PartialEq)]
/// Errors which can happen during distributed key generation
#[non_exhaustive]
pub enum DkgError {
    #[error("missing public shares from {0:?}")]
    /// The public shares which were missing
    MissingPublicShares(Vec<u32>),
    #[error("missing private shares for/from {0:?}")]
    /// The private shares which were missing
    MissingPrivateShares(Vec<(u32, u32)>),
    #[error("bad public shares {0:?}")]
    /// The public shares that failed to verify or were the wrong size
    BadPublicShares(Vec<u32>),
    #[error("bad private shares {0:?}")]
    /// The private shares which failed to verify
    BadPrivateShares(Vec<u32>),
    #[error("point error {0:?}")]
    /// An error during point operations
    Point(#[from] PointError),
    #[error("integer conversion error")]
    /// An error during integer conversion operations
    TryFromInt,
}

impl From<TryFromIntError> for DkgError {
    fn from(_e: TryFromIntError) -> Self {
        Self::TryFromInt
    }
}

#[derive(Error, Debug, Clone, PartialEq)]
/// Errors in the saved state of a signer, found when loading it
#[non_exhaustive]
pub enum LoadError {
    #[error("the threshold is zero")]
    /// The threshold is zero
    ZeroThreshold,
    #[error("expected 1 party, got {0}")]
    /// A `v2` signer is one party, and the state has another number of them
    PartyCount(usize),
    #[error("the private keys of party {0} are not the ones for its key IDs")]
    /// A `v1` party must have exactly one private key, for its own key ID.  A `v2` party must have
    /// one for each of its key IDs, or none at all before its first DKG round.
    PrivateKeys(u32),
}

#[derive(Error, Debug, Clone, Serialize, Deserialize, PartialEq)]
/// Errors which can happen when combining the nonces of a signing round
#[non_exhaustive]
pub enum NonceError {
    #[error("bad number of nonces (expected {0}, one for each party, got {1})")]
    /// There was not exactly one nonce for each party
    BadCount(usize, usize),
    #[error("point error {0:?}")]
    /// An error during point operations
    Point(#[from] PointError),
}

#[derive(Error, Debug, Clone, Serialize, Deserialize, PartialEq)]
/// Errors which can happen when a signer makes its signature shares
#[non_exhaustive]
pub enum SigningError {
    #[error("nonce error: {0}")]
    /// The nonces of the signing round could not be combined
    Nonce(#[from] NonceError),
    #[error("no private key for key ID {0}")]
    /// The signer has no private key for one of its key IDs, as before its first DKG round
    MissingPrivateKey(u32),
}

#[derive(Error, Debug, Clone, Serialize, Deserialize, PartialEq)]
/// Errors which can happen during signature aggregation
#[non_exhaustive]
pub enum AggregatorError {
    #[error("bad poly commitments {0:?}")]
    /// The polynomial commitments which failed verification or were the wrong size
    BadPolyCommitments(Vec<Scalar>),
    #[error("bad nonce length (expected {0} got {1})")]
    /// The nonce length was the wrong size
    BadNonceLen(usize, usize),
    #[error("bad party keys from {0:?}")]
    /// The party public keys which failed
    BadPartyKeys(Vec<u32>),
    #[error("bad party sigs from {0:?}")]
    /// The party signatures which failed to verify
    BadPartySigs(Vec<u32>),
    #[error("bad group sig")]
    /// The aggregate group signature failed to verify
    BadGroupSig,
    #[error("point error {0:?}")]
    /// An error during point operations
    Point(#[from] PointError),
    #[error("the aggregator has no group key")]
    /// The aggregator was used before it was initialized with polynomial commitments
    MissingGroupKey,
    #[error("integer conversion error")]
    /// An error during integer conversion operations
    TryFromInt,
}

impl From<NonceError> for AggregatorError {
    fn from(e: NonceError) -> Self {
        match e {
            NonceError::BadCount(expected, got) => Self::BadNonceLen(expected, got),
            NonceError::Point(e) => Self::Point(e),
        }
    }
}

impl From<TryFromIntError> for AggregatorError {
    fn from(_e: TryFromIntError) -> Self {
        Self::TryFromInt
    }
}

#[derive(Error, Debug, Clone, PartialEq)]
/// Errors which can happen during encryption
#[non_exhaustive]
pub enum EncryptionError {
    #[error("AES nonce was missing from the buffer")]
    /// AES nonce was missing from the buffer
    MissingNonce,
    #[error("AES data was missing from the buffer")]
    /// AES data was missing from the buffer
    MissingData,
    #[error("AES GCM error {0:?}")]
    /// Wrapped aes_gcm::Error, an opaque type
    AesGcm(AesGcmError),
    /// Wrapped elliptic_curve::Error
    #[error("Elliptic curve error {0:?}")]
    EllipticCurveError(EllipticCurveError),
}

impl From<AesGcmError> for EncryptionError {
    fn from(e: AesGcmError) -> Self {
        Self::AesGcm(e)
    }
}

impl From<EllipticCurveError> for EncryptionError {
    fn from(e: EllipticCurveError) -> Self {
        Self::EllipticCurveError(e)
    }
}
