use rand_core::{CryptoRng, RngCore};
use std::{collections::BTreeMap, fmt::Debug};

use hashbrown::{HashMap, HashSet};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use tracing::warn;

use crate::{
    common::{MerkleRoot, PolyCommitment, PublicNonce, SignatureShare, TupleProof},
    curve::{
        ecdsa,
        point::{Point, G},
        scalar::Scalar,
    },
    schnorr,
    state_machine::PublicKeys,
    util::hash_to_scalar,
};

/// Trait to encapsulate sign/verify, users only need to impl hash
///
/// # What `hash` must feed the hasher
///
/// A packet's signature protects exactly the bytes `hash` feeds the hasher, and nothing else.  A
/// field that is left out can be changed in transit without the signature noticing.  Two
/// variable-length fields written one after the other with no lengths can trade bytes between
/// them, again without the signature noticing.  Every implementation therefore follows one rule,
/// under which two different messages never feed the hasher the same bytes:
///
/// 1. Start with the domain tag: the protocol label, the wire version
///    ([`WIRE_VERSION`]), then the message's own tag.  The label and the tag are byte
///    strings (see 4).  The label comes first so that nothing else signed with the same key can
///    be taken for a WSTS message.
/// 2. Hash every field, in the order the struct declares them.  Destructure `self` with no `..`
///    and bind every field to a name, never to `_`, so that a field added later does not compile
///    until it is hashed.  No field is skipped.
/// 3. Integers are hashed as their fixed-width big-endian bytes, and a `bool` as one byte, `0` or
///    `1`.  A `Point` is hashed as its 33-byte compressed encoding, a `Scalar` as its 32
///    big-endian bytes, and a byte array of fixed size as its bytes.  No `usize` reaches the
///    hasher.
/// 4. Anything of variable length is preceded by its length as a `u64` in big-endian bytes: the
///    number of bytes for a byte string, the number of elements for a list, the number of entries
///    for a set or a map.
/// 5. A set is hashed in ascending order of its elements, and a map in ascending order of its
///    keys, each entry as the key followed by the value.  The iteration order of a `HashSet` or a
///    `HashMap` is not the same on both ends of a connection.
/// 6. An enum is hashed as one byte naming the variant, then the variant's fields by this rule.
///    The byte for each variant is written out in the implementation and never reused.
/// 7. An `Option` is hashed as one byte, `0` for `None` and `1` for `Some`, then the value.  A
///    tuple is hashed as its elements in order.
/// 8. A field whose type is itself `Signable` is hashed by calling its `hash`, domain tag
///    included.
///
/// Each message has two tests.  One changes every one of its fields in turn and expects `verify`
/// to fail.  The other hashes a fixed instance and compares the digest with a recorded value, so
/// that a change to the order of the fields, to a variant's byte or to an encoding cannot pass
/// unnoticed.
pub trait Signable {
    /// Hash this object in a consistent way so it can be signed/verified
    fn hash(&self, hasher: &mut Sha256);

    /// Sign a hash of this object using the passed private key
    fn sign(&self, private_key: &Scalar) -> Result<Vec<u8>, ecdsa::Error> {
        let mut hasher = Sha256::new();

        self.hash(&mut hasher);

        let hash = hasher.finalize();
        match ecdsa::Signature::new(hash.as_slice(), private_key) {
            Ok(sig) => Ok(sig.to_bytes().to_vec()),
            Err(e) => Err(e),
        }
    }

    /// Verify a hash of this object using the passed public key
    fn verify(&self, signature: &[u8], public_key: &ecdsa::PublicKey) -> bool {
        let mut hasher = Sha256::new();

        self.hash(&mut hasher);

        let hash = hasher.finalize();
        let sig = match ecdsa::Signature::try_from(signature) {
            Ok(sig) => sig,
            Err(_) => return false,
        };

        sig.verify(hash.as_slice(), public_key)
    }
}

/// Protocol label that starts every signed hash, digest and challenge in this module, so that
/// nothing else signed with the same key can be taken for a WSTS message
const SIGNED_LABEL: &[u8] = b"WSTS";

/// Version of what nodes send each other, carried in [`Packet::version`] and hashed into every
/// signature.  Two nodes with different values can't take part in the same round.
///
/// This is not the version of the crate.  Raise it for any change to the bytes a message feeds the
/// hasher before it is signed, or to how a [`Packet`] or anything inside it is serialized: a field
/// or an enum variant added, removed, renamed or moved, or a type encoded differently.
pub const WIRE_VERSION: u32 = 16;

/// Hash a length, as rule 4 of [`Signable`] puts one before every variable-length item
fn hash_len(hasher: &mut Sha256, len: usize) {
    hasher.update((len as u64).to_be_bytes());
}

/// Hash a byte string of variable length
fn hash_bytes(hasher: &mut Sha256, bytes: &[u8]) {
    hash_len(hasher, bytes.len());
    hasher.update(bytes);
}

/// Hash the domain tag that starts every signed hash: label, version, then the message's tag
fn hash_tag(hasher: &mut Sha256, tag: &[u8]) {
    hash_bytes(hasher, SIGNED_LABEL);
    hasher.update(WIRE_VERSION.to_be_bytes());
    hash_bytes(hasher, tag);
}

/// Hash a point as its 33-byte compressed encoding
fn hash_point(hasher: &mut Sha256, point: &Point) {
    hasher.update(point.compress().as_bytes());
}

/// Hash a scalar as its 32 big-endian bytes
fn hash_scalar(hasher: &mut Sha256, scalar: &Scalar) {
    hasher.update(scalar.to_bytes());
}

/// Hash a list of IDs
fn hash_ids(hasher: &mut Sha256, ids: &[u32]) {
    hash_len(hasher, ids.len());
    for id in ids {
        hasher.update(id.to_be_bytes());
    }
}

/// Hash a set of IDs, in ascending order
fn hash_id_set(hasher: &mut Sha256, ids: &HashSet<u32>) {
    let mut ids: Vec<u32> = ids.iter().copied().collect();
    ids.sort_unstable();
    hash_ids(hasher, &ids);
}

#[allow(non_snake_case)]
fn hash_schnorr_proof(hasher: &mut Sha256, proof: &schnorr::Proof) {
    let schnorr::Proof { R, s } = proof;
    hash_point(hasher, R);
    hash_scalar(hasher, s);
}

fn hash_schnorr_id(hasher: &mut Sha256, id: &schnorr::ID) {
    let schnorr::ID { id, proof } = id;
    hash_scalar(hasher, id);
    hash_schnorr_proof(hasher, proof);
}

fn hash_poly_commitment(hasher: &mut Sha256, comm: &PolyCommitment) {
    let PolyCommitment { id, poly } = comm;
    hash_schnorr_id(hasher, id);
    hash_len(hasher, poly.len());
    for a in poly {
        hash_point(hasher, a);
    }
}

/// Hash a list of (party_id, commitment)
fn hash_comms(hasher: &mut Sha256, comms: &[(u32, PolyCommitment)]) {
    hash_len(hasher, comms.len());
    for (party_id, comm) in comms {
        hasher.update(party_id.to_be_bytes());
        hash_poly_commitment(hasher, comm);
    }
}

#[allow(non_snake_case)]
fn hash_tuple_proof(hasher: &mut Sha256, proof: &TupleProof) {
    let TupleProof { R, rB, z } = proof;
    hash_point(hasher, R);
    hash_point(hasher, rB);
    hash_scalar(hasher, z);
}

#[allow(non_snake_case)]
fn hash_public_nonce(hasher: &mut Sha256, nonce: &PublicNonce) {
    let PublicNonce { D, E } = nonce;
    hash_point(hasher, D);
    hash_point(hasher, E);
}

fn hash_signature_share(hasher: &mut Sha256, share: &SignatureShare) {
    let SignatureShare { id, z_i, key_ids } = share;
    hasher.update(id.to_be_bytes());
    hash_scalar(hasher, z_i);
    hash_ids(hasher, key_ids);
}

fn hash_bad_private_share(hasher: &mut Sha256, share: &BadPrivateShare) {
    let BadPrivateShare {
        shared_key,
        tuple_proof,
    } = share;
    hash_point(hasher, shared_key);
    hash_tuple_proof(hasher, tuple_proof);
}

fn hash_dkg_failure(hasher: &mut Sha256, failure: &DkgFailure) {
    match failure {
        DkgFailure::Threshold => hasher.update([0u8]),
        DkgFailure::BadState => hasher.update([1u8]),
        DkgFailure::MissingPublicShares(signer_ids) => {
            hasher.update([2u8]);
            hash_id_set(hasher, signer_ids);
        }
        DkgFailure::BadPublicShares(signer_ids) => {
            hasher.update([3u8]);
            hash_id_set(hasher, signer_ids);
        }
        DkgFailure::MissingPrivateShares(signer_ids) => {
            hasher.update([4u8]);
            hash_id_set(hasher, signer_ids);
        }
        DkgFailure::BadPrivateShares(shares) => {
            hasher.update([5u8]);
            hash_len(hasher, shares.len());
            let mut signer_ids: Vec<u32> = shares.keys().copied().collect();
            signer_ids.sort_unstable();
            for signer_id in &signer_ids {
                hasher.update(signer_id.to_be_bytes());
                hash_bad_private_share(hasher, &shares[signer_id]);
            }
        }
        DkgFailure::PrivateSharesDigestMismatch => hasher.update([6u8]),
    }
}

fn hash_dkg_status(hasher: &mut Sha256, status: &DkgStatus) {
    match status {
        DkgStatus::Success => hasher.update([0u8]),
        DkgStatus::Failure(failure) => {
            hasher.update([1u8]);
            hash_dkg_failure(hasher, failure);
        }
    }
}

fn hash_signature_type(hasher: &mut Sha256, signature_type: &SignatureType) {
    match signature_type {
        SignatureType::Frost => hasher.update([0u8]),
        SignatureType::Schnorr => hasher.update([1u8]),
        SignatureType::Taproot(merkle_root) => {
            hasher.update([2u8]);
            match merkle_root {
                None => hasher.update([0u8]),
                Some(merkle_root) => {
                    hasher.update([1u8]);
                    hasher.update(merkle_root);
                }
            }
        }
    }
}

#[derive(Clone, Serialize, Deserialize, Debug, PartialEq)]
/// A bad private share
pub struct BadPrivateShare {
    /// the DH shared key between these participants
    pub shared_key: Point,
    /// prooof that the shared key is a valid DH tuple as per chaum-pedersen
    pub tuple_proof: TupleProof,
}

#[derive(Clone, Serialize, Deserialize, Debug, PartialEq)]
/// Final DKG status after receiving public and private shares
pub enum DkgFailure {
    /// DKG threshold not met
    Threshold,
    /// Signer was in the wrong internal state to complete DKG
    BadState,
    /// DKG public shares were missing from these signer_ids
    MissingPublicShares(HashSet<u32>),
    /// DKG public shares were bad from these signer_ids
    BadPublicShares(HashSet<u32>),
    /// DKG private shares were missing from these signer_ids
    MissingPrivateShares(HashSet<u32>),
    /// DKG private shares were bad from these signer_ids
    BadPrivateShares(HashMap<u32, BadPrivateShare>),
    /// The coordinator's `DkgEndBegin` echoed a private shares digest that differs from the
    /// private shares this signer accepted, so the signer refused to complete DKG.  An honest
    /// coordinator aborts on any mismatch before sending `DkgEndBegin`, so this indicates a faulty
    /// or equivocating coordinator rather than a faulty signer.
    PrivateSharesDigestMismatch,
}

#[derive(Clone, Serialize, Deserialize, Debug, PartialEq)]
/// Final DKG status after receiving public and private shares
pub enum DkgStatus {
    /// DKG completed successfully
    Success,
    /// DKG failed
    Failure(DkgFailure),
}

#[derive(Clone, Serialize, Deserialize, Debug, PartialEq)]
#[allow(clippy::large_enum_variant)]
/// Encapsulation of all possible network message types
pub enum Message {
    /// Tell signers to begin DKG by sending DKG public shares
    DkgBegin(DkgBegin),
    /// Send DKG public shares
    DkgPublicShares(DkgPublicShares),
    /// Tell signers the coordinator has received all expected public shares
    DkgPublicSharesDone(DkgPublicSharesDone),
    /// Acknowledge receipt of DkgPublicSharesDone
    DkgPublicSharesDoneAck(DkgPublicSharesDoneAck),
    /// Tell signers to send DKG private shares
    DkgPrivateBegin(DkgPrivateBegin),
    /// Send DKG private shares
    DkgPrivateShares(DkgPrivateShares),
    /// Tell signers the coordinator has received all expected private shares
    DkgPrivateSharesDone(DkgPrivateSharesDone),
    /// Acknowledge receipt of DkgPrivateSharesDone
    DkgPrivateSharesDoneAck(DkgPrivateSharesDoneAck),
    /// Tell signers to compute shares and send DKG end
    DkgEndBegin(DkgEndBegin),
    /// Tell coordinator that DKG is complete
    DkgEnd(DkgEnd),
    /// Tell signers to send signing nonces
    NonceRequest(NonceRequest),
    /// Tell coordinator signing nonces
    NonceResponse(NonceResponse),
    /// Tell signers to construct signature shares
    SignatureShareRequest(SignatureShareRequest),
    /// Tell coordinator signature shares
    SignatureShareResponse(SignatureShareResponse),
}

impl Signable for Message {
    fn hash(&self, hasher: &mut Sha256) {
        match self {
            Message::DkgBegin(msg) => msg.hash(hasher),
            Message::DkgPublicShares(msg) => msg.hash(hasher),
            Message::DkgPublicSharesDone(msg) => msg.hash(hasher),
            Message::DkgPublicSharesDoneAck(msg) => msg.hash(hasher),
            Message::DkgPrivateBegin(msg) => msg.hash(hasher),
            Message::DkgPrivateShares(msg) => msg.hash(hasher),
            Message::DkgPrivateSharesDone(msg) => msg.hash(hasher),
            Message::DkgPrivateSharesDoneAck(msg) => msg.hash(hasher),
            Message::DkgEndBegin(msg) => msg.hash(hasher),
            Message::DkgEnd(msg) => msg.hash(hasher),
            Message::NonceRequest(msg) => msg.hash(hasher),
            Message::NonceResponse(msg) => msg.hash(hasher),
            Message::SignatureShareRequest(msg) => msg.hash(hasher),
            Message::SignatureShareResponse(msg) => msg.hash(hasher),
        }
    }
}

#[derive(Clone, Serialize, Deserialize, Debug, PartialEq)]
/// DKG begin message from coordinator to signers
pub struct DkgBegin {
    /// DKG round ID
    pub dkg_id: u64,
    /// ID of the DKG round that produced the group key the coordinator holds as this round
    /// starts, or `None` if it holds none.  A signer that finished a round the coordinator did not
    /// learns from it which key to keep.
    ///
    /// An application that keeps the key itself must give it to the coordinator, in the `key` of
    /// the `SavedState` it loads, before it starts a round.  Signers can't tell a coordinator that
    /// was not given its key from one that has none, and after two such rounds they can be left
    /// without it.
    pub key_dkg_id: Option<u64>,
}

impl Signable for DkgBegin {
    fn hash(&self, hasher: &mut Sha256) {
        let Self { dkg_id, key_dkg_id } = self;
        hash_tag(hasher, b"DKG_BEGIN");
        hasher.update(dkg_id.to_be_bytes());
        match key_dkg_id {
            None => hasher.update([0u8]),
            Some(key_dkg_id) => {
                hasher.update([1u8]);
                hasher.update(key_dkg_id.to_be_bytes());
            }
        }
    }
}

#[derive(Clone, Serialize, Deserialize, Debug, PartialEq)]
/// DKG public shares message from signer to all signers and coordinator
pub struct DkgPublicShares {
    /// DKG round ID
    pub dkg_id: u64,
    /// Signer ID
    pub signer_id: u32,
    /// List of (party_id, commitment)
    pub comms: Vec<(u32, PolyCommitment)>,
    /// Ephemeral public key for key exchange
    pub kex_public_key: Point,
    /// Proof of knowledge of kex_private_key
    pub kex_proof: schnorr::Proof,
}

#[allow(non_snake_case)]
impl DkgPublicShares {
    /// construct a proof of knowledge of kex_private_key
    pub fn kex_prove<RNG: RngCore + CryptoRng>(
        dkg_id: u64,
        signer_id: u32,
        comms: &Vec<(u32, PolyCommitment)>,
        kex_private_key: &Scalar,
        rng: &mut RNG,
    ) -> schnorr::Proof {
        let r = Scalar::random(rng);
        let R = r * G;
        let kex_public_key = kex_private_key * G;
        let c = Self::kex_challenge(&R, dkg_id, signer_id, comms, &kex_public_key);
        let s = r + c * kex_private_key;

        schnorr::Proof { R, s }
    }

    /// verify a proof of knowledge of kex_private_key
    pub fn kex_verify(&self) -> bool {
        let c = Self::kex_challenge(
            &self.kex_proof.R,
            self.dkg_id,
            self.signer_id,
            &self.comms,
            &self.kex_public_key,
        );
        self.kex_proof.s * G == self.kex_proof.R + c * self.kex_public_key
    }

    /// construct the challenge for a proof of knowledge of kex_private_key
    // `comms` stays a `&Vec` so that callers which let this signature infer its type still build
    #[allow(clippy::ptr_arg)]
    pub fn kex_challenge(
        R: &Point,
        dkg_id: u64,
        signer_id: u32,
        comms: &Vec<(u32, PolyCommitment)>,
        kex_public_key: &Point,
    ) -> Scalar {
        let mut hasher = Sha256::new();

        hash_tag(&mut hasher, b"DKG_PUBLIC_SHARES/KEX_SCHNORR_PROOF");
        hash_point(&mut hasher, R);
        hasher.update(dkg_id.to_be_bytes());
        hasher.update(signer_id.to_be_bytes());
        hash_point(&mut hasher, kex_public_key);
        hash_comms(&mut hasher, comms);

        hash_to_scalar(&mut hasher)
    }
}

impl Signable for DkgPublicShares {
    fn hash(&self, hasher: &mut Sha256) {
        let Self {
            dkg_id,
            signer_id,
            comms,
            kex_public_key,
            kex_proof,
        } = self;
        hash_tag(hasher, b"DKG_PUBLIC_SHARES");
        hasher.update(dkg_id.to_be_bytes());
        hasher.update(signer_id.to_be_bytes());
        hash_comms(hasher, comms);
        hash_point(hasher, kex_public_key);
        hash_schnorr_proof(hasher, kex_proof);
    }
}

/// Compute a digest over an accepted set of DKG public shares, keyed by signer ID.
///
/// Signers and the coordinator compare this value before any private shares are sent, so that a
/// signer who sent different public shares to different participants is caught before the round
/// can produce a group key that honest participants disagree about.  Each [`DkgPublicShares`] is
/// fed to the hasher by its own [`Signable::hash`], so the digest covers exactly what the
/// message's signature covers: every field, including the schnorr ID proofs and the key exchange
/// public key and proof, since private shares are encrypted to the latter.  Signers are visited
/// in ascending signer ID order.
pub fn dkg_public_shares_digest(
    dkg_id: u64,
    dkg_public_shares: &BTreeMap<u32, DkgPublicShares>,
) -> [u8; 32] {
    let mut hasher = Sha256::new();

    hash_tag(&mut hasher, b"DKG_PUBLIC_SHARES_DIGEST");
    hasher.update(dkg_id.to_be_bytes());
    hash_len(&mut hasher, dkg_public_shares.len());
    for (signer_id, shares) in dkg_public_shares {
        hasher.update(signer_id.to_be_bytes());
        shares.hash(&mut hasher);
    }

    hasher.finalize().into()
}

#[derive(Clone, Serialize, Deserialize, Debug, PartialEq)]
/// DKG public shares done message from coordinator to signers
pub struct DkgPublicSharesDone {
    /// DKG round ID
    pub dkg_id: u64,
    /// Signer IDs that the coordinator received public shares from
    pub signer_ids: Vec<u32>,
}

impl Signable for DkgPublicSharesDone {
    fn hash(&self, hasher: &mut Sha256) {
        let Self { dkg_id, signer_ids } = self;
        hash_tag(hasher, b"DKG_PUBLIC_SHARES_DONE");
        hasher.update(dkg_id.to_be_bytes());
        hash_ids(hasher, signer_ids);
    }
}

#[derive(Clone, Serialize, Deserialize, Debug, PartialEq)]
/// DKG public shares done acknowledgment from signer to coordinator
pub struct DkgPublicSharesDoneAck {
    /// DKG round ID
    pub dkg_id: u64,
    /// Signer ID
    pub signer_id: u32,
    /// [`dkg_public_shares_digest`] of the public shares this signer accepted
    pub public_shares_digest: [u8; 32],
}

impl Signable for DkgPublicSharesDoneAck {
    fn hash(&self, hasher: &mut Sha256) {
        let Self {
            dkg_id,
            signer_id,
            public_shares_digest,
        } = self;
        hash_tag(hasher, b"DKG_PUBLIC_SHARES_DONE_ACK");
        hasher.update(dkg_id.to_be_bytes());
        hasher.update(signer_id.to_be_bytes());
        hasher.update(public_shares_digest);
    }
}

#[derive(Clone, Serialize, Deserialize, Debug, PartialEq)]
/// DKG private begin message from signer to all signers and coordinator
pub struct DkgPrivateBegin {
    /// DKG round ID
    pub dkg_id: u64,
    /// Signer IDs who responded in time for this DKG round
    pub signer_ids: Vec<u32>,
    /// Key IDs who responded in time for this DKG round
    pub key_ids: Vec<u32>,
    /// [`dkg_public_shares_digest`] of the public shares the coordinator accepted, echoed so that
    /// signers need not trust the coordinator to have compared it against every ack
    pub public_shares_digest: [u8; 32],
}

impl Signable for DkgPrivateBegin {
    fn hash(&self, hasher: &mut Sha256) {
        let Self {
            dkg_id,
            signer_ids,
            key_ids,
            public_shares_digest,
        } = self;
        hash_tag(hasher, b"DKG_PRIVATE_BEGIN");
        hasher.update(dkg_id.to_be_bytes());
        hash_ids(hasher, signer_ids);
        hash_ids(hasher, key_ids);
        hasher.update(public_shares_digest);
    }
}

#[derive(Clone, Serialize, Deserialize, Debug, PartialEq)]
/// DKG private shares message from signer to all signers and coordinator
pub struct DkgPrivateShares {
    /// DKG round ID
    pub dkg_id: u64,
    /// Signer ID
    pub signer_id: u32,
    /// List of (src_party_id, Map(dst_key_id, encrypted_share))
    pub shares: Vec<(u32, HashMap<u32, Vec<u8>>)>,
}

impl Signable for DkgPrivateShares {
    fn hash(&self, hasher: &mut Sha256) {
        let Self {
            dkg_id,
            signer_id,
            shares,
        } = self;
        hash_tag(hasher, b"DKG_PRIVATE_SHARES");
        hasher.update(dkg_id.to_be_bytes());
        hasher.update(signer_id.to_be_bytes());
        hash_len(hasher, shares.len());
        for (src_party_id, encrypted_shares) in shares {
            hasher.update(src_party_id.to_be_bytes());
            hash_len(hasher, encrypted_shares.len());
            let mut dst_key_ids: Vec<u32> = encrypted_shares.keys().copied().collect();
            dst_key_ids.sort_unstable();
            for dst_key_id in &dst_key_ids {
                hasher.update(dst_key_id.to_be_bytes());
                hash_bytes(hasher, &encrypted_shares[dst_key_id]);
            }
        }
    }
}

/// Compute a digest over a received set of DKG private shares, keyed by signer ID.
///
/// The private-shares counterpart of [`dkg_public_shares_digest`], compared by signers and the
/// coordinator before DKG ends, so that a signer who sent different private shares to different
/// participants (for instance a bad share to one and a good share to another, under the same key
/// exchange key) is caught before any honest signer computes its key shares.  Every
/// [`DkgPrivateShares`] is broadcast with all of its ciphertexts, so every participant digests the
/// same bytes.  Each message is fed to the hasher by its own [`Signable::hash`], so the digest
/// covers exactly what the message's signature covers.  Signers are visited in ascending signer
/// ID order.
pub fn dkg_private_shares_digest(
    dkg_id: u64,
    dkg_private_shares: &BTreeMap<u32, DkgPrivateShares>,
) -> [u8; 32] {
    let mut hasher = Sha256::new();

    hash_tag(&mut hasher, b"DKG_PRIVATE_SHARES_DIGEST");
    hasher.update(dkg_id.to_be_bytes());
    hash_len(&mut hasher, dkg_private_shares.len());
    for (signer_id, shares) in dkg_private_shares {
        hasher.update(signer_id.to_be_bytes());
        shares.hash(&mut hasher);
    }

    hasher.finalize().into()
}

#[derive(Clone, Serialize, Deserialize, Debug, PartialEq)]
/// DKG private shares done message from coordinator to signers
pub struct DkgPrivateSharesDone {
    /// DKG round ID
    pub dkg_id: u64,
    /// Signer IDs that the coordinator received private shares from
    pub signer_ids: Vec<u32>,
}

impl Signable for DkgPrivateSharesDone {
    fn hash(&self, hasher: &mut Sha256) {
        let Self { dkg_id, signer_ids } = self;
        hash_tag(hasher, b"DKG_PRIVATE_SHARES_DONE");
        hasher.update(dkg_id.to_be_bytes());
        hash_ids(hasher, signer_ids);
    }
}

#[derive(Clone, Serialize, Deserialize, Debug, PartialEq)]
/// DKG private shares done acknowledgment from signer to coordinator
pub struct DkgPrivateSharesDoneAck {
    /// DKG round ID
    pub dkg_id: u64,
    /// Signer ID
    pub signer_id: u32,
    /// [`dkg_private_shares_digest`] of the private shares this signer accepted
    pub private_shares_digest: [u8; 32],
}

impl Signable for DkgPrivateSharesDoneAck {
    fn hash(&self, hasher: &mut Sha256) {
        let Self {
            dkg_id,
            signer_id,
            private_shares_digest,
        } = self;
        hash_tag(hasher, b"DKG_PRIVATE_SHARES_DONE_ACK");
        hasher.update(dkg_id.to_be_bytes());
        hasher.update(signer_id.to_be_bytes());
        hasher.update(private_shares_digest);
    }
}

#[derive(Clone, Serialize, Deserialize, Debug, PartialEq)]
/// DKG end begin message from signer to all signers and coordinator
pub struct DkgEndBegin {
    /// DKG round ID
    pub dkg_id: u64,
    /// Signer IDs who responded in time for this DKG round
    pub signer_ids: Vec<u32>,
    /// Key IDs who responded in time for this DKG round
    pub key_ids: Vec<u32>,
    /// [`dkg_private_shares_digest`] of the private shares the coordinator accepted, echoed so
    /// that signers need not trust the coordinator to have compared it against every ack
    pub private_shares_digest: [u8; 32],
}

impl Signable for DkgEndBegin {
    fn hash(&self, hasher: &mut Sha256) {
        let Self {
            dkg_id,
            signer_ids,
            key_ids,
            private_shares_digest,
        } = self;
        hash_tag(hasher, b"DKG_END_BEGIN");
        hasher.update(dkg_id.to_be_bytes());
        hash_ids(hasher, signer_ids);
        hash_ids(hasher, key_ids);
        hasher.update(private_shares_digest);
    }
}

#[derive(Clone, Serialize, Deserialize, Debug, PartialEq)]
/// DKG end message from signers to coordinator
pub struct DkgEnd {
    /// DKG round ID
    pub dkg_id: u64,
    /// Signer ID
    pub signer_id: u32,
    /// DKG status for this Signer after receiving public/private shares
    pub status: DkgStatus,
}

impl Signable for DkgEnd {
    fn hash(&self, hasher: &mut Sha256) {
        let Self {
            dkg_id,
            signer_id,
            status,
        } = self;
        hash_tag(hasher, b"DKG_END");
        hasher.update(dkg_id.to_be_bytes());
        hasher.update(signer_id.to_be_bytes());
        hash_dkg_status(hasher, status);
    }
}

#[derive(Clone, Serialize, Deserialize, PartialEq)]
/// Nonce request message from coordinator to signers
pub struct NonceRequest {
    /// ID of the DKG round that produced the key being signed under, not of any round in progress
    pub dkg_id: u64,
    /// Signing round ID.  It only goes up for as long as the key is used: signers ignore a request
    /// whose `(sign_id, sign_iter_id)` is not above that of every request they answered under the
    /// key, so an old request sent again has no effect.
    pub sign_id: u64,
    /// Signing round iteration ID, which only goes up within one `sign_id`
    pub sign_iter_id: u64,
    /// The message to sign
    pub message: Vec<u8>,
    /// What type of signature to create
    pub signature_type: SignatureType,
}

impl Debug for NonceRequest {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("NonceRequest")
            .field("dkg_id", &self.dkg_id)
            .field("sign_id", &self.sign_id)
            .field("sign_iter_id", &self.sign_iter_id)
            .field("message", &hex::encode(&self.message))
            .field("signature_type", &self.signature_type)
            .finish()
    }
}

impl Signable for NonceRequest {
    fn hash(&self, hasher: &mut Sha256) {
        let Self {
            dkg_id,
            sign_id,
            sign_iter_id,
            message,
            signature_type,
        } = self;
        hash_tag(hasher, b"NONCE_REQUEST");
        hasher.update(dkg_id.to_be_bytes());
        hasher.update(sign_id.to_be_bytes());
        hasher.update(sign_iter_id.to_be_bytes());
        hash_bytes(hasher, message);
        hash_signature_type(hasher, signature_type);
    }
}

#[derive(Clone, Serialize, Deserialize, PartialEq)]
/// Nonce response message from signers to coordinator
pub struct NonceResponse {
    /// ID of the DKG round that produced the key being signed under, not of any round in progress
    pub dkg_id: u64,
    /// Signing round ID
    pub sign_id: u64,
    /// Signing round iteration ID
    pub sign_iter_id: u64,
    /// Signer ID
    pub signer_id: u32,
    /// Key IDs
    pub key_ids: Vec<u32>,
    /// Public nonces
    pub nonces: Vec<PublicNonce>,
    /// Bytes being signed
    pub message: Vec<u8>,
}

impl Debug for NonceResponse {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("NonceResponse")
            .field("dkg_id", &self.dkg_id)
            .field("sign_id", &self.sign_id)
            .field("sign_iter_id", &self.sign_iter_id)
            .field("signer_id", &self.signer_id)
            .field("key_ids", &self.key_ids)
            .field(
                "nonces",
                &self
                    .nonces
                    .iter()
                    .map(|x| x.to_string())
                    .collect::<Vec<_>>(),
            )
            .field("message", &hex::encode(&self.message))
            .finish()
    }
}

impl Signable for NonceResponse {
    fn hash(&self, hasher: &mut Sha256) {
        let Self {
            dkg_id,
            sign_id,
            sign_iter_id,
            signer_id,
            key_ids,
            nonces,
            message,
        } = self;
        hash_tag(hasher, b"NONCE_RESPONSE");
        hasher.update(dkg_id.to_be_bytes());
        hasher.update(sign_id.to_be_bytes());
        hasher.update(sign_iter_id.to_be_bytes());
        hasher.update(signer_id.to_be_bytes());
        hash_ids(hasher, key_ids);
        hash_len(hasher, nonces.len());
        for nonce in nonces {
            hash_public_nonce(hasher, nonce);
        }
        hash_bytes(hasher, message);
    }
}

#[derive(Clone, Copy, Serialize, Deserialize, Debug, PartialEq)]
/// Signature type
pub enum SignatureType {
    /// FROST signature
    Frost,
    /// BIP-340 Schnorr proof
    Schnorr,
    /// BIP-341 Taproot style schnorr proof with a merkle root
    Taproot(Option<MerkleRoot>),
}

#[derive(Clone, Serialize, Deserialize, PartialEq)]
/// Signature share request message from coordinator to signers
pub struct SignatureShareRequest {
    /// ID of the DKG round that produced the key being signed under, not of any round in progress
    pub dkg_id: u64,
    /// Signing round ID
    pub sign_id: u64,
    /// Signing round iteration ID
    pub sign_iter_id: u64,
    /// Nonces responses used for this signature
    pub nonce_responses: Vec<NonceResponse>,
    /// Bytes to sign
    pub message: Vec<u8>,
    /// What type of signature to create
    pub signature_type: SignatureType,
}

impl Debug for SignatureShareRequest {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("SignatureShareRequest")
            .field("dkg_id", &self.dkg_id)
            .field("sign_id", &self.sign_id)
            .field("sign_iter_id", &self.sign_iter_id)
            .field("nonce_responses", &self.nonce_responses)
            .field("message", &hex::encode(&self.message))
            .field("signature_type", &self.signature_type)
            .finish()
    }
}

impl Signable for SignatureShareRequest {
    fn hash(&self, hasher: &mut Sha256) {
        let Self {
            dkg_id,
            sign_id,
            sign_iter_id,
            nonce_responses,
            message,
            signature_type,
        } = self;
        hash_tag(hasher, b"SIGNATURE_SHARE_REQUEST");
        hasher.update(dkg_id.to_be_bytes());
        hasher.update(sign_id.to_be_bytes());
        hasher.update(sign_iter_id.to_be_bytes());
        hash_len(hasher, nonce_responses.len());
        for nonce_response in nonce_responses {
            nonce_response.hash(hasher);
        }
        hash_bytes(hasher, message);
        hash_signature_type(hasher, signature_type);
    }
}

#[derive(Clone, Serialize, Deserialize, Debug, PartialEq)]
/// Signature share response message from signers to coordinator
pub struct SignatureShareResponse {
    /// ID of the DKG round that produced the key being signed under, not of any round in progress
    pub dkg_id: u64,
    /// Signing round ID
    pub sign_id: u64,
    /// Signing round iteration ID
    pub sign_iter_id: u64,
    /// Signer ID
    pub signer_id: u32,
    /// Signature shares from this Signer
    pub signature_shares: Vec<SignatureShare>,
}

impl Signable for SignatureShareResponse {
    fn hash(&self, hasher: &mut Sha256) {
        let Self {
            dkg_id,
            sign_id,
            sign_iter_id,
            signer_id,
            signature_shares,
        } = self;
        hash_tag(hasher, b"SIGNATURE_SHARE_RESPONSE");
        hasher.update(dkg_id.to_be_bytes());
        hasher.update(sign_id.to_be_bytes());
        hasher.update(sign_iter_id.to_be_bytes());
        hasher.update(signer_id.to_be_bytes());
        hash_len(hasher, signature_shares.len());
        for signature_share in signature_shares {
            hash_signature_share(hasher, signature_share);
        }
    }
}

#[derive(Serialize, Deserialize, Clone, PartialEq)]
/// Network packets need to be signed so they can be verified
pub struct Packet {
    /// The [`WIRE_VERSION`] of the node that made this packet.
    ///
    /// Signers and coordinators check it before anything else, and refuse a packet whose version is
    /// not their own with a `PacketVersion` error.  The check comes before the signature, so the
    /// error proves nothing about the sender: anyone who can change a packet in transit can cause
    /// it.  Don't blame a signer for it.
    ///
    /// Whether a packet from another version can be deserialized at all depends on the message and
    /// on the format the application uses, so a deserialization error can also mean mixed versions.
    /// Releases before 16.0.0 have no such field, which reads as `0` in a format that names its
    /// fields.  An application with its own encoding must send this number and restore it on
    /// receipt: filling in `WIRE_VERSION` on receipt defeats the check.
    #[serde(default)]
    pub version: u32,
    /// The message to sign
    pub msg: Message,
    /// The bytes of the signature
    pub sig: Vec<u8>,
}

impl Debug for Packet {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Packet")
            .field("version", &self.version)
            .field("msg", &self.msg)
            .field("sig", &hex::encode(&self.sig))
            .finish()
    }
}

impl Packet {
    /// This function verifies the packet's signature, returning true if the signature is valid,
    /// i.e. is appropriately signed by either the provided coordinator or one of the provided signer public keys
    ///
    /// A packet whose `version` is not [`WIRE_VERSION`] is not valid.  Every signature covers that
    /// constant, so a packet that gets past this check has its `version` covered too.
    pub fn verify(
        &self,
        signers_public_keys: &PublicKeys,
        coordinator_public_key: &ecdsa::PublicKey,
    ) -> bool {
        if self.version != WIRE_VERSION {
            warn!(
                "Received a packet with version {}, expected {WIRE_VERSION}.",
                self.version
            );
            return false;
        }
        match &self.msg {
            Message::DkgBegin(msg) => {
                if !msg.verify(&self.sig, coordinator_public_key) {
                    warn!("Received a DkgBegin message with an invalid signature.");
                    return false;
                }
            }
            Message::DkgPrivateBegin(msg) => {
                if !msg.verify(&self.sig, coordinator_public_key) {
                    warn!("Received a DkgPrivateBegin message with an invalid signature.");
                    return false;
                }
            }
            Message::DkgEndBegin(msg) => {
                if !msg.verify(&self.sig, coordinator_public_key) {
                    warn!("Received a DkgEndBegin message with an invalid signature.");
                    return false;
                }
            }
            Message::DkgEnd(msg) => {
                if let Some(public_key) = signers_public_keys.signers.get(&msg.signer_id) {
                    if !msg.verify(&self.sig, public_key) {
                        warn!("Received a DkgPublicEnd message with an invalid signature.");
                        return false;
                    }
                } else {
                    warn!(
                        "Received a DkgPublicEnd message with an unknown id: {}",
                        msg.signer_id
                    );
                    return false;
                }
            }
            Message::DkgPublicShares(msg) => {
                if let Some(public_key) = signers_public_keys.signers.get(&msg.signer_id) {
                    if !msg.verify(&self.sig, public_key) {
                        warn!("Received a DkgPublicShares message with an invalid signature.");
                        return false;
                    }
                } else {
                    warn!(
                        "Received a DkgPublicShares message with an unknown id: {}",
                        msg.signer_id
                    );
                    return false;
                }
            }
            Message::DkgPublicSharesDone(msg) => {
                if !msg.verify(&self.sig, coordinator_public_key) {
                    warn!("Received a DkgPublicSharesDone message with an invalid signature.");
                    return false;
                }
            }
            Message::DkgPublicSharesDoneAck(msg) => {
                if let Some(public_key) = signers_public_keys.signers.get(&msg.signer_id) {
                    if !msg.verify(&self.sig, public_key) {
                        warn!(
                            "Received a DkgPublicSharesDoneAck message with an invalid signature."
                        );
                        return false;
                    }
                } else {
                    warn!(
                        "Received a DkgPublicSharesDoneAck message with an unknown id: {}",
                        msg.signer_id
                    );
                    return false;
                }
            }
            Message::DkgPrivateShares(msg) => {
                // Private shares have key IDs from [0, N) to reference IDs from [1, N]
                // in Frost V4 to enable easy indexing hence ID + 1
                // TODO: Once Frost V5 is released, this off by one adjustment will no longer be required
                if let Some(public_key) = signers_public_keys.signers.get(&msg.signer_id) {
                    if !msg.verify(&self.sig, public_key) {
                        warn!("Received a DkgPrivateShares message with an invalid signature from signer_id {} key {}", msg.signer_id, &public_key);
                        return false;
                    }
                } else {
                    warn!(
                        "Received a DkgPrivateShares message with an unknown id: {}",
                        msg.signer_id
                    );
                    return false;
                }
            }
            Message::DkgPrivateSharesDone(msg) => {
                if !msg.verify(&self.sig, coordinator_public_key) {
                    warn!("Received a DkgPrivateSharesDone message with an invalid signature.");
                    return false;
                }
            }
            Message::DkgPrivateSharesDoneAck(msg) => {
                if let Some(public_key) = signers_public_keys.signers.get(&msg.signer_id) {
                    if !msg.verify(&self.sig, public_key) {
                        warn!(
                            "Received a DkgPrivateSharesDoneAck message with an invalid signature."
                        );
                        return false;
                    }
                } else {
                    warn!(
                        "Received a DkgPrivateSharesDoneAck message with an unknown id: {}",
                        msg.signer_id
                    );
                    return false;
                }
            }
            Message::NonceRequest(msg) => {
                if !msg.verify(&self.sig, coordinator_public_key) {
                    warn!("Received a NonceRequest message with an invalid signature.");
                    return false;
                }
            }
            Message::NonceResponse(msg) => {
                if let Some(public_key) = signers_public_keys.signers.get(&msg.signer_id) {
                    if !msg.verify(&self.sig, public_key) {
                        warn!("Received a NonceResponse message with an invalid signature.");
                        return false;
                    }
                } else {
                    warn!(
                        "Received a NonceResponse message with an unknown id: {}",
                        msg.signer_id
                    );
                    return false;
                }
            }
            Message::SignatureShareRequest(msg) => {
                if !msg.verify(&self.sig, coordinator_public_key) {
                    warn!("Received a SignatureShareRequest message with an invalid signature.");
                    return false;
                }
            }
            Message::SignatureShareResponse(msg) => {
                if let Some(public_key) = signers_public_keys.signers.get(&msg.signer_id) {
                    if !msg.verify(&self.sig, public_key) {
                        warn!(
                            "Received a SignatureShareResponse message with an invalid signature."
                        );
                        return false;
                    }
                } else {
                    warn!(
                        "Received a SignatureShareResponse message with an unknown id: {}",
                        msg.signer_id
                    );
                    return false;
                }
            }
        }
        true
    }
}

#[cfg(test)]
mod test {
    use super::*;
    use crate::schnorr::ID;
    use rand_core::OsRng;
    use rand_core::{CryptoRng, RngCore};

    #[derive(Clone, Debug)]
    #[allow(dead_code)]
    pub struct TestConfig {
        pub coordinator_private_key: Scalar,
        pub coordinator_public_key: ecdsa::PublicKey,
        pub signer_private_key: Scalar,
        pub signer_public_key: ecdsa::PublicKey,
        pub public_keys: PublicKeys,
    }

    impl TestConfig {
        pub fn new<RNG: RngCore + CryptoRng>(rng: &mut RNG) -> Self {
            let coordinator_private_key = Scalar::random(rng);
            let coordinator_public_key = ecdsa::PublicKey::new(&coordinator_private_key).unwrap();
            let signer_private_key = Scalar::random(rng);
            let signer_public_key = ecdsa::PublicKey::new(&signer_private_key).unwrap();

            let mut signer_ids_map = HashMap::new();
            let mut signer_key_ids = HashMap::new();
            let mut key_ids_map = HashMap::new();
            let mut key_ids_set = HashSet::new();
            signer_ids_map.insert(0, signer_public_key);
            key_ids_map.insert(1, signer_public_key);
            key_ids_set.insert(1);
            signer_key_ids.insert(0, key_ids_set);

            let public_keys = PublicKeys {
                signers: signer_ids_map,
                key_ids: key_ids_map,
                signer_key_ids,
            };

            Self {
                coordinator_private_key,
                coordinator_public_key,
                signer_private_key,
                signer_public_key,
                public_keys,
            }
        }
    }

    impl Default for TestConfig {
        fn default() -> Self {
            let mut rng = OsRng;
            Self::new(&mut rng)
        }
    }

    #[test]
    fn dkg_begin_verify_msg() {
        let test_config = TestConfig::default();
        let dkg_begin = DkgBegin {
            dkg_id: 0,
            key_dkg_id: None,
        };
        let dkg_private_begin = DkgPrivateBegin {
            dkg_id: 0,
            key_ids: Default::default(),
            signer_ids: Default::default(),
            public_shares_digest: Default::default(),
        };
        let msg = Message::DkgBegin(dkg_begin.clone());
        let coordinator_packet_dkg_begin = Packet {
            version: WIRE_VERSION,
            sig: dkg_begin
                .sign(&test_config.coordinator_private_key)
                .expect("Failed to sign"),
            msg: msg.clone(),
        };
        let signer_packet_dkg_begin = Packet {
            version: WIRE_VERSION,
            sig: dkg_begin
                .sign(&test_config.signer_private_key)
                .expect("Failed to sign"),
            msg,
        };

        assert!(coordinator_packet_dkg_begin.verify(
            &test_config.public_keys,
            &test_config.coordinator_public_key
        ));
        assert!(!signer_packet_dkg_begin.verify(
            &test_config.public_keys,
            &test_config.coordinator_public_key
        ));

        let msg = Message::DkgPrivateBegin(dkg_private_begin.clone());
        let coordinator_packet_dkg_private_begin = Packet {
            version: WIRE_VERSION,
            sig: dkg_private_begin
                .sign(&test_config.coordinator_private_key)
                .expect("Failed to sign"),
            msg: msg.clone(),
        };
        let signer_packet_dkg_private_begin = Packet {
            version: WIRE_VERSION,
            sig: dkg_private_begin
                .sign(&test_config.signer_private_key)
                .expect("Failed to sign"),
            msg,
        };

        assert!(coordinator_packet_dkg_private_begin.verify(
            &test_config.public_keys,
            &test_config.coordinator_public_key
        ));
        assert!(!signer_packet_dkg_private_begin.verify(
            &test_config.public_keys,
            &test_config.coordinator_public_key
        ));
    }

    #[test]
    fn dkg_public_shares_verify_msg() {
        let ctx = 0u64.to_be_bytes();
        let mut rng = OsRng;
        let test_config = TestConfig::default();
        let public_shares = DkgPublicShares {
            dkg_id: 0,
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
        let msg = Message::DkgPublicShares(public_shares.clone());
        let coordinator_packet_dkg_public_shares = Packet {
            version: WIRE_VERSION,
            sig: public_shares
                .sign(&test_config.coordinator_private_key)
                .expect("Failed to sign"),
            msg: msg.clone(),
        };
        let signer_packet_dkg_public_shares = Packet {
            version: WIRE_VERSION,
            sig: public_shares
                .sign(&test_config.signer_private_key)
                .expect("Failed to sign"),
            msg,
        };

        assert!(!coordinator_packet_dkg_public_shares.verify(
            &test_config.public_keys,
            &test_config.coordinator_public_key
        ));
        assert!(signer_packet_dkg_public_shares.verify(
            &test_config.public_keys,
            &test_config.coordinator_public_key
        ));

        // change the kex_public_key but keep the previous signature
        let mitm_signer_packet_dkg_public_shares = Packet {
            version: WIRE_VERSION,
            sig: signer_packet_dkg_public_shares.sig,
            msg: Message::DkgPublicShares(DkgPublicShares {
                kex_public_key: Point::from(Scalar::random(&mut rng)),
                ..public_shares
            }),
        };
        // packet should no longer verify
        assert!(!mitm_signer_packet_dkg_public_shares.verify(
            &test_config.public_keys,
            &test_config.coordinator_public_key
        ));
    }

    #[test]
    fn dkg_private_shares_verify_msg() {
        let test_config = TestConfig::default();
        let private_shares = DkgPrivateShares {
            dkg_id: 0,
            signer_id: 0,
            shares: vec![(0, HashMap::new())],
        };
        let msg = Message::DkgPrivateShares(private_shares.clone());
        let coordinator_packet_dkg_private_shares = Packet {
            version: WIRE_VERSION,
            sig: private_shares
                .sign(&test_config.coordinator_private_key)
                .expect("Failed to sign"),
            msg: msg.clone(),
        };
        let signer_packet_dkg_private_shares = Packet {
            version: WIRE_VERSION,
            sig: private_shares
                .sign(&test_config.signer_private_key)
                .expect("Failed to sign"),
            msg,
        };

        assert!(!coordinator_packet_dkg_private_shares.verify(
            &test_config.public_keys,
            &test_config.coordinator_public_key
        ));
        assert!(signer_packet_dkg_private_shares.verify(
            &test_config.public_keys,
            &test_config.coordinator_public_key
        ));
    }

    #[test]
    fn dkg_end_verify_msg() {
        let test_config = TestConfig::default();
        let dkg_end = DkgEnd {
            dkg_id: 0,
            signer_id: 0,
            status: DkgStatus::Success,
        };
        let msg = Message::DkgEnd(dkg_end.clone());

        let coordinator_packet_dkg_end = Packet {
            version: WIRE_VERSION,
            sig: dkg_end
                .sign(&test_config.coordinator_private_key)
                .expect("Failed to sign"),
            msg: msg.clone(),
        };
        let signer_packet_dkg_end = Packet {
            version: WIRE_VERSION,
            sig: dkg_end
                .sign(&test_config.signer_private_key)
                .expect("Failed to sign"),
            msg,
        };
        assert!(!coordinator_packet_dkg_end.verify(
            &test_config.public_keys,
            &test_config.coordinator_public_key
        ));
        assert!(signer_packet_dkg_end.verify(
            &test_config.public_keys,
            &test_config.coordinator_public_key
        ));
    }
    #[test]
    fn nonce_request_verify_msg() {
        let test_config = TestConfig::default();
        let nonce_request = NonceRequest {
            dkg_id: 0,
            sign_id: 0,
            sign_iter_id: 0,
            message: vec![],
            signature_type: SignatureType::Frost,
        };
        let msg = Message::NonceRequest(nonce_request.clone());
        let coordinator_packet_nonce_request = Packet {
            version: WIRE_VERSION,
            sig: nonce_request
                .sign(&test_config.coordinator_private_key)
                .expect("Failed to sign"),
            msg: msg.clone(),
        };
        let signer_packet_nonce_request = Packet {
            version: WIRE_VERSION,
            sig: nonce_request
                .sign(&test_config.signer_private_key)
                .expect("Failed to sign"),
            msg,
        };
        assert!(coordinator_packet_nonce_request.verify(
            &test_config.public_keys,
            &test_config.coordinator_public_key
        ));
        assert!(!signer_packet_nonce_request.verify(
            &test_config.public_keys,
            &test_config.coordinator_public_key
        ));
    }
    #[test]
    fn nonce_response_verify_msg() {
        let test_config = TestConfig::default();

        let nonce_response = NonceResponse {
            dkg_id: 0,
            sign_id: 0,
            sign_iter_id: 0,
            signer_id: 0,
            key_ids: vec![],
            nonces: vec![],
            message: vec![],
        };
        let msg = Message::NonceResponse(nonce_response.clone());
        let coordinator_packet_nonce_response = Packet {
            version: WIRE_VERSION,
            sig: nonce_response
                .sign(&test_config.coordinator_private_key)
                .expect("Failed to sign"),
            msg: msg.clone(),
        };
        let signer_packet_nonce_response = Packet {
            version: WIRE_VERSION,
            sig: nonce_response
                .sign(&test_config.signer_private_key)
                .expect("Failed to sign"),
            msg,
        };
        assert!(!coordinator_packet_nonce_response.verify(
            &test_config.public_keys,
            &test_config.coordinator_public_key
        ));
        assert!(signer_packet_nonce_response.verify(
            &test_config.public_keys,
            &test_config.coordinator_public_key
        ));
    }

    #[test]
    fn signature_share_request_verify_msg() {
        let test_config = TestConfig::default();
        let signature_share_request = SignatureShareRequest {
            dkg_id: 0,
            sign_id: 0,
            sign_iter_id: 0,
            nonce_responses: vec![],
            message: vec![],
            signature_type: SignatureType::Frost,
        };
        let msg = Message::SignatureShareRequest(signature_share_request.clone());
        let coordinator_packet_signature_share_request = Packet {
            version: WIRE_VERSION,
            sig: signature_share_request
                .sign(&test_config.coordinator_private_key)
                .expect("Failed to sign"),
            msg: msg.clone(),
        };
        let signer_packet_signature_share_request = Packet {
            version: WIRE_VERSION,
            sig: signature_share_request
                .sign(&test_config.signer_private_key)
                .expect("Failed to sign"),
            msg,
        };
        assert!(coordinator_packet_signature_share_request.verify(
            &test_config.public_keys,
            &test_config.coordinator_public_key
        ));
        assert!(!signer_packet_signature_share_request.verify(
            &test_config.public_keys,
            &test_config.coordinator_public_key
        ));
    }

    #[test]
    fn signature_share_response_verify_msg() {
        let test_config = TestConfig::default();

        let signature_share_response = SignatureShareResponse {
            dkg_id: 0,
            sign_id: 0,
            sign_iter_id: 0,
            signer_id: 0,
            signature_shares: vec![],
        };
        let msg = Message::SignatureShareResponse(signature_share_response.clone());
        let coordinator_packet_signature_share_response = Packet {
            version: WIRE_VERSION,
            sig: signature_share_response
                .sign(&test_config.coordinator_private_key)
                .expect("Failed to sign"),
            msg: msg.clone(),
        };
        let signer_packet_signature_share_response = Packet {
            version: WIRE_VERSION,
            sig: signature_share_response
                .sign(&test_config.signer_private_key)
                .expect("Failed to sign"),
            msg,
        };
        assert!(!coordinator_packet_signature_share_response.verify(
            &test_config.public_keys,
            &test_config.coordinator_public_key
        ));
        assert!(signer_packet_signature_share_response.verify(
            &test_config.public_keys,
            &test_config.coordinator_public_key
        ));
    }

    #[test]
    fn signature_share_response_wrapped_verify_msg() {
        let test_config = TestConfig::default();

        let signature_share_response = SignatureShareResponse {
            dkg_id: 0,
            sign_id: 0,
            sign_iter_id: 0,
            signer_id: 0,
            signature_shares: vec![],
        };
        let msg = Message::SignatureShareResponse(signature_share_response.clone());
        let sig = msg
            .sign(&test_config.coordinator_private_key)
            .expect("Failed to sign");
        assert!(msg.verify(&sig, &test_config.coordinator_public_key));
    }

    fn digest_test_shares<RNG: RngCore + CryptoRng>(
        signer_id: u32,
        rng: &mut RNG,
    ) -> DkgPublicShares {
        let ctx = 0u64.to_be_bytes();
        let comms = (0..2u32)
            .map(|i| {
                let party_id = signer_id * 2 + i;
                (
                    party_id,
                    PolyCommitment {
                        id: ID::new(&Scalar::from(party_id), &Scalar::random(rng), &ctx, rng),
                        poly: vec![Point::from(Scalar::random(rng)); 2],
                    },
                )
            })
            .collect();
        DkgPublicShares {
            dkg_id: 7,
            signer_id,
            comms,
            kex_public_key: Point::from(Scalar::random(rng)),
            kex_proof: schnorr::Proof {
                R: Point::from(Scalar::random(rng)),
                s: Scalar::random(rng),
            },
        }
    }

    #[test]
    fn dkg_public_shares_digest_covers_every_field() {
        let mut rng = OsRng;
        let shares: BTreeMap<u32, DkgPublicShares> = (0..2u32)
            .map(|signer_id| (signer_id, digest_test_shares(signer_id, &mut rng)))
            .collect();
        let digest = dkg_public_shares_digest(7, &shares);
        assert_eq!(digest, dkg_public_shares_digest(7, &shares.clone()));

        let other_point = Point::from(Scalar::random(&mut rng));
        let other_scalar = Scalar::random(&mut rng);
        type Mutation = Box<dyn Fn(&mut BTreeMap<u32, DkgPublicShares>)>;
        let mutations: Vec<(&str, Mutation)> = vec![
            (
                "drop a signer",
                Box::new(|m| {
                    m.remove(&1);
                }),
            ),
            (
                "shares dkg_id",
                Box::new(|m| m.get_mut(&1).unwrap().dkg_id += 1),
            ),
            (
                "shares signer_id",
                Box::new(|m| m.get_mut(&1).unwrap().signer_id += 1),
            ),
            (
                "kex_public_key",
                Box::new(move |m| m.get_mut(&1).unwrap().kex_public_key = other_point),
            ),
            (
                "kex_proof R",
                Box::new(move |m| m.get_mut(&1).unwrap().kex_proof.R = other_point),
            ),
            (
                "kex_proof s",
                Box::new(move |m| m.get_mut(&1).unwrap().kex_proof.s = other_scalar),
            ),
            (
                "party_id",
                Box::new(|m| m.get_mut(&1).unwrap().comms[1].0 += 10),
            ),
            (
                "ID id",
                Box::new(move |m| m.get_mut(&1).unwrap().comms[1].1.id.id = other_scalar),
            ),
            (
                "ID proof R",
                Box::new(move |m| m.get_mut(&1).unwrap().comms[1].1.id.proof.R = other_point),
            ),
            (
                "ID proof s",
                Box::new(move |m| m.get_mut(&1).unwrap().comms[1].1.id.proof.s = other_scalar),
            ),
            (
                "poly point",
                Box::new(move |m| m.get_mut(&1).unwrap().comms[1].1.poly[1] = other_point),
            ),
            (
                "poly length",
                Box::new(|m| {
                    m.get_mut(&1).unwrap().comms[1].1.poly.pop();
                }),
            ),
            (
                "comms length",
                Box::new(|m| {
                    m.get_mut(&1).unwrap().comms.pop();
                }),
            ),
        ];
        for (name, mutate) in mutations {
            let mut mutated = shares.clone();
            mutate(&mut mutated);
            assert_ne!(
                digest,
                dkg_public_shares_digest(7, &mutated),
                "digest does not cover {name}"
            );
        }
        assert_ne!(
            digest,
            dkg_public_shares_digest(8, &shares),
            "digest does not cover dkg_id"
        );
    }

    #[test]
    fn public_shares_digest_is_signed() {
        let test_config = TestConfig::default();
        let public_key = &test_config.coordinator_public_key;

        let ack = DkgPublicSharesDoneAck {
            dkg_id: 0,
            signer_id: 0,
            public_shares_digest: [1u8; 32],
        };
        let sig = ack.sign(&test_config.coordinator_private_key).unwrap();
        assert!(ack.verify(&sig, public_key));
        let mut tampered = ack.clone();
        tampered.public_shares_digest[0] ^= 1;
        assert!(!tampered.verify(&sig, public_key));

        let begin = DkgPrivateBegin {
            dkg_id: 0,
            signer_ids: vec![0],
            key_ids: vec![1],
            public_shares_digest: [1u8; 32],
        };
        let sig = begin.sign(&test_config.coordinator_private_key).unwrap();
        assert!(begin.verify(&sig, public_key));
        let mut tampered = begin.clone();
        tampered.public_shares_digest[0] ^= 1;
        assert!(!tampered.verify(&sig, public_key));
    }

    fn digest_test_private_shares<RNG: RngCore + CryptoRng>(
        signer_id: u32,
        rng: &mut RNG,
    ) -> DkgPrivateShares {
        let shares = (0..2u32)
            .map(|i| {
                let encrypted: HashMap<u32, Vec<u8>> = (1..=6u32)
                    .map(|key_id| {
                        let mut bytes = vec![0u8; 60];
                        rng.fill_bytes(&mut bytes);
                        (key_id, bytes)
                    })
                    .collect();
                (signer_id * 2 + i, encrypted)
            })
            .collect();
        DkgPrivateShares {
            dkg_id: 7,
            signer_id,
            shares,
        }
    }

    #[test]
    fn dkg_private_shares_digest_covers_every_field() {
        let mut rng = OsRng;
        let shares: BTreeMap<u32, DkgPrivateShares> = (0..2u32)
            .map(|signer_id| (signer_id, digest_test_private_shares(signer_id, &mut rng)))
            .collect();
        let digest = dkg_private_shares_digest(7, &shares);
        assert_eq!(digest, dkg_private_shares_digest(7, &shares.clone()));

        // The ciphertexts live in a HashMap, so the digest must not depend on its iteration
        // order: rebuild every map with a different capacity and the reverse insertion order.
        let mut reordered = shares.clone();
        for msg in reordered.values_mut() {
            for (_, encrypted) in msg.shares.iter_mut() {
                let mut entries: Vec<(u32, Vec<u8>)> = encrypted.drain().collect();
                entries.sort_unstable_by_key(|(key_id, _)| core::cmp::Reverse(*key_id));
                let mut rebuilt = HashMap::with_capacity(64);
                for (key_id, bytes) in entries {
                    rebuilt.insert(key_id, bytes);
                }
                *encrypted = rebuilt;
            }
        }
        assert_eq!(digest, dkg_private_shares_digest(7, &reordered));

        type Mutation = Box<dyn Fn(&mut BTreeMap<u32, DkgPrivateShares>)>;
        let mutations: Vec<(&str, Mutation)> = vec![
            (
                "drop a signer",
                Box::new(|m| {
                    m.remove(&1);
                }),
            ),
            (
                "shares dkg_id",
                Box::new(|m| m.get_mut(&1).unwrap().dkg_id += 1),
            ),
            (
                "shares signer_id",
                Box::new(|m| m.get_mut(&1).unwrap().signer_id += 1),
            ),
            (
                "src party_id",
                Box::new(|m| m.get_mut(&1).unwrap().shares[1].0 += 10),
            ),
            (
                "dst key_id",
                Box::new(|m| {
                    let encrypted = &mut m.get_mut(&1).unwrap().shares[1].1;
                    let bytes = encrypted.remove(&6).unwrap();
                    encrypted.insert(60, bytes);
                }),
            ),
            (
                "ciphertext byte",
                Box::new(|m| m.get_mut(&1).unwrap().shares[1].1.get_mut(&3).unwrap()[5] ^= 1),
            ),
            (
                "ciphertext length",
                Box::new(|m| {
                    m.get_mut(&1).unwrap().shares[1]
                        .1
                        .get_mut(&3)
                        .unwrap()
                        .pop();
                }),
            ),
            (
                "number of keys",
                Box::new(|m| {
                    m.get_mut(&1).unwrap().shares[1].1.remove(&6);
                }),
            ),
            (
                "number of parties",
                Box::new(|m| {
                    m.get_mut(&1).unwrap().shares.pop();
                }),
            ),
        ];
        for (name, mutate) in mutations {
            let mut mutated = shares.clone();
            mutate(&mut mutated);
            assert_ne!(
                digest,
                dkg_private_shares_digest(7, &mutated),
                "digest does not cover {name}"
            );
        }
        assert_ne!(
            digest,
            dkg_private_shares_digest(8, &shares),
            "digest does not cover dkg_id"
        );
    }

    #[test]
    fn private_shares_digest_is_signed() {
        let test_config = TestConfig::default();
        let public_key = &test_config.coordinator_public_key;

        let ack = DkgPrivateSharesDoneAck {
            dkg_id: 0,
            signer_id: 0,
            private_shares_digest: [1u8; 32],
        };
        let sig = ack.sign(&test_config.coordinator_private_key).unwrap();
        assert!(ack.verify(&sig, public_key));
        let mut tampered = ack.clone();
        tampered.private_shares_digest[0] ^= 1;
        assert!(!tampered.verify(&sig, public_key));

        let begin = DkgEndBegin {
            dkg_id: 0,
            signer_ids: vec![0],
            key_ids: vec![1],
            private_shares_digest: [1u8; 32],
        };
        let sig = begin.sign(&test_config.coordinator_private_key).unwrap();
        assert!(begin.verify(&sig, public_key));
        let mut tampered = begin.clone();
        tampered.private_shares_digest[0] ^= 1;
        assert!(!tampered.verify(&sig, public_key));
    }

    /// A named change to a message
    type Change<M> = (&'static str, fn(&mut M));

    /// Sign `msg`, then make each change in turn to a copy of it and expect the signature to fail
    fn every_change_is_noticed<M: Signable + Clone>(msg: &M, changes: Vec<Change<M>>) {
        let mut rng = OsRng;
        let private_key = Scalar::random(&mut rng);
        let public_key = ecdsa::PublicKey::new(&private_key).unwrap();
        let sig = msg.sign(&private_key).unwrap();
        assert!(msg.verify(&sig, &public_key));

        for (what, change) in changes {
            let mut changed = msg.clone();
            change(&mut changed);
            assert!(
                !changed.verify(&sig, &public_key),
                "the signature still verifies after a change to {what}"
            );
        }
    }

    /// The hex of what `msg` is signed over
    fn signed_digest<M: Signable>(msg: &M) -> String {
        let mut hasher = Sha256::new();
        msg.hash(&mut hasher);
        hex::encode(hasher.finalize())
    }

    fn fixed_scalar(n: u32) -> Scalar {
        Scalar::from(n)
    }

    fn fixed_point(n: u32) -> Point {
        Point::from(Scalar::from(n))
    }

    fn fixed_poly_commitment(n: u32) -> PolyCommitment {
        PolyCommitment {
            id: ID {
                id: fixed_scalar(n),
                proof: schnorr::Proof {
                    R: fixed_point(n + 1),
                    s: fixed_scalar(n + 2),
                },
            },
            poly: vec![fixed_point(n + 3), fixed_point(n + 4)],
        }
    }

    fn fixed_dkg_public_shares() -> DkgPublicShares {
        DkgPublicShares {
            dkg_id: 1,
            signer_id: 2,
            comms: vec![
                (3, fixed_poly_commitment(10)),
                (4, fixed_poly_commitment(20)),
            ],
            kex_public_key: fixed_point(30),
            kex_proof: schnorr::Proof {
                R: fixed_point(31),
                s: fixed_scalar(32),
            },
        }
    }

    fn fixed_dkg_private_begin() -> DkgPrivateBegin {
        DkgPrivateBegin {
            dkg_id: 1,
            signer_ids: vec![0, 1],
            key_ids: vec![1, 2, 3],
            public_shares_digest: [7u8; 32],
        }
    }

    fn fixed_dkg_private_shares() -> DkgPrivateShares {
        DkgPrivateShares {
            dkg_id: 1,
            signer_id: 2,
            shares: vec![
                (
                    3,
                    HashMap::from_iter([(1, vec![1u8, 2, 3]), (2, vec![4u8, 5])]),
                ),
                (4, HashMap::from_iter([(1, vec![6u8])])),
            ],
        }
    }

    fn fixed_dkg_end_begin() -> DkgEndBegin {
        DkgEndBegin {
            dkg_id: 1,
            signer_ids: vec![0, 1],
            key_ids: vec![1, 2, 3],
            private_shares_digest: [7u8; 32],
        }
    }

    fn fixed_bad_private_share(n: u32) -> BadPrivateShare {
        BadPrivateShare {
            shared_key: fixed_point(n),
            tuple_proof: TupleProof {
                R: fixed_point(n + 1),
                rB: fixed_point(n + 2),
                z: fixed_scalar(n + 3),
            },
        }
    }

    fn fixed_dkg_end() -> DkgEnd {
        DkgEnd {
            dkg_id: 1,
            signer_id: 2,
            status: DkgStatus::Failure(DkgFailure::BadPrivateShares(HashMap::from_iter([
                (3, fixed_bad_private_share(40)),
                (1, fixed_bad_private_share(50)),
            ]))),
        }
    }

    fn fixed_nonce_request() -> NonceRequest {
        NonceRequest {
            dkg_id: 1,
            sign_id: 2,
            sign_iter_id: 3,
            message: b"message".to_vec(),
            signature_type: SignatureType::Taproot(Some([9u8; 32])),
        }
    }

    fn fixed_nonce_response() -> NonceResponse {
        NonceResponse {
            dkg_id: 1,
            sign_id: 2,
            sign_iter_id: 3,
            signer_id: 4,
            key_ids: vec![5, 6],
            nonces: vec![
                PublicNonce {
                    D: fixed_point(60),
                    E: fixed_point(61),
                },
                PublicNonce {
                    D: fixed_point(62),
                    E: fixed_point(63),
                },
            ],
            message: b"message".to_vec(),
        }
    }

    fn fixed_signature_share_request() -> SignatureShareRequest {
        SignatureShareRequest {
            dkg_id: 1,
            sign_id: 2,
            sign_iter_id: 3,
            nonce_responses: vec![fixed_nonce_response()],
            message: b"message".to_vec(),
            signature_type: SignatureType::Schnorr,
        }
    }

    fn fixed_signature_share_response() -> SignatureShareResponse {
        SignatureShareResponse {
            dkg_id: 1,
            sign_id: 2,
            sign_iter_id: 3,
            signer_id: 4,
            signature_shares: vec![
                SignatureShare {
                    id: 5,
                    z_i: fixed_scalar(70),
                    key_ids: vec![5, 6],
                },
                SignatureShare {
                    id: 7,
                    z_i: fixed_scalar(71),
                    key_ids: vec![7],
                },
            ],
        }
    }

    /// What each message is signed over, for one fixed instance of each.
    ///
    /// These pin the signed format.  A change to the order of the fields, to the byte of an enum
    /// variant or to how a point or a scalar is encoded changes a value here, and means that two
    /// nodes on either side of the change can't verify each other's packets.  Don't update a
    /// value without also changing `WIRE_VERSION`.
    #[test]
    fn signed_hash_known_answers() {
        let public_shares = BTreeMap::from_iter([(2, fixed_dkg_public_shares())]);
        let private_shares = BTreeMap::from_iter([(2, fixed_dkg_private_shares())]);
        let kex_challenge = {
            let shares = fixed_dkg_public_shares();
            DkgPublicShares::kex_challenge(
                &shares.kex_proof.R,
                shares.dkg_id,
                shares.signer_id,
                &shares.comms,
                &shares.kex_public_key,
            )
        };
        let answers = [
            (
                "DkgBegin, no key",
                signed_digest(&DkgBegin {
                    dkg_id: 1,
                    key_dkg_id: None,
                }),
                "d5f522c81420440fce5eef1863bca3fbc1c717f5da16b07b5e1184658cd0304f",
            ),
            (
                "DkgBegin, held key",
                signed_digest(&DkgBegin {
                    dkg_id: 3,
                    key_dkg_id: Some(1),
                }),
                "99d97a828a04fbd65e269d7db8fd51f3feb4841c9c6a754b899c778ac2af3b8d",
            ),
            (
                "DkgPublicShares",
                signed_digest(&fixed_dkg_public_shares()),
                "473df5d3fa8bb3028d27c59249cf35988f83bfe820b60ee05aa473f71109042b",
            ),
            (
                "DkgPublicSharesDone",
                signed_digest(&DkgPublicSharesDone {
                    dkg_id: 1,
                    signer_ids: vec![0, 1, 2],
                }),
                "ea6c4c303a256da65d0f7ccfa0709f48860841a0322c4d44ddc28be0c6dd06df",
            ),
            (
                "DkgPublicSharesDoneAck",
                signed_digest(&DkgPublicSharesDoneAck {
                    dkg_id: 1,
                    signer_id: 2,
                    public_shares_digest: [7u8; 32],
                }),
                "d5cb69ab6a48f03867e4edf7c32d6b091b382baf8938623c39a5b7f1096809f3",
            ),
            (
                "DkgPrivateBegin",
                signed_digest(&fixed_dkg_private_begin()),
                "a00ce01085b4b9c01872089dbe03c0a24562be6c2aa7767637db80c1e70b8586",
            ),
            (
                "DkgPrivateShares",
                signed_digest(&fixed_dkg_private_shares()),
                "fde218a958280cd351bb1b25d09b2c9c4ccfce9df502340630b976a392aa45a7",
            ),
            (
                "DkgPrivateSharesDone",
                signed_digest(&DkgPrivateSharesDone {
                    dkg_id: 1,
                    signer_ids: vec![0, 1, 2],
                }),
                "79c6cf7222843e64294f789fcaf3152b05f3f1ae965b0435d6401e76882f2f74",
            ),
            (
                "DkgPrivateSharesDoneAck",
                signed_digest(&DkgPrivateSharesDoneAck {
                    dkg_id: 1,
                    signer_id: 2,
                    private_shares_digest: [7u8; 32],
                }),
                "1674faa0342c88a52f60ac67e28c00af4d4d36f5f511a4a10a1c3551aed4327c",
            ),
            (
                "DkgEndBegin",
                signed_digest(&fixed_dkg_end_begin()),
                "c95c63949c64a2beb0e94221dacc9fcf803f0bdf7764c2d5008662d02c2850dd",
            ),
            (
                "DkgEnd",
                signed_digest(&fixed_dkg_end()),
                "4e84ffbc53418565ac0e2f7611f10dd00385c78dabc60b5a39b7e177f350c3db",
            ),
            (
                "DkgEnd, success",
                signed_digest(&DkgEnd {
                    dkg_id: 1,
                    signer_id: 2,
                    status: DkgStatus::Success,
                }),
                "777f16c3aef6dd364dacf729501dd42bcb220e088ccddbb65fe159e581ec1c4c",
            ),
            (
                "DkgEnd, bad public shares",
                signed_digest(&DkgEnd {
                    dkg_id: 1,
                    signer_id: 2,
                    status: DkgStatus::Failure(DkgFailure::BadPublicShares(HashSet::from_iter([
                        3u32, 1, 2,
                    ]))),
                }),
                "59068439a3d9a405dd5d313f930b5445f3ff9757335dd4811cbbda6f83626eee",
            ),
            (
                "NonceRequest, taproot with no merkle root",
                signed_digest(&NonceRequest {
                    signature_type: SignatureType::Taproot(None),
                    ..fixed_nonce_request()
                }),
                "f1559889bcc2d548bfaf88ec472c424cef049c36ba69b05574136d97d0775a81",
            ),
            (
                "NonceRequest",
                signed_digest(&fixed_nonce_request()),
                "5b8dcba21626e393cf033ca73c04eee7d7ca360a69471166916efc02d9c46115",
            ),
            (
                "NonceResponse",
                signed_digest(&fixed_nonce_response()),
                "6bb40065922e18840800e8e43f482d838506ae4b24faf12816fb240088d74042",
            ),
            (
                "SignatureShareRequest",
                signed_digest(&fixed_signature_share_request()),
                "fdd39eca2b1f92d6ddfb65ed145dce110890466b9d871cdca815318908af709c",
            ),
            (
                "SignatureShareResponse",
                signed_digest(&fixed_signature_share_response()),
                "ab1e236d569958d35f08af1bc1464da67b69abaa80c7326c440cab123937fb1d",
            ),
            (
                "dkg_public_shares_digest",
                hex::encode(dkg_public_shares_digest(1, &public_shares)),
                "6c82f7d377baae488476fc0e1abb33355ce2d40d4d638c95541147f4dd926032",
            ),
            (
                "dkg_private_shares_digest",
                hex::encode(dkg_private_shares_digest(1, &private_shares)),
                "07c4f28630d327109e2456896ac71baa958204c45a6f77b0b44125069ae8c61e",
            ),
            (
                "kex_challenge",
                hex::encode(kex_challenge.to_bytes()),
                "749e92636e352580be73ec0accc693d7df2595bb84dad0f85881ee9a00b47a69",
            ),
        ];

        let wrong: Vec<String> = answers
            .iter()
            .filter(|(_, digest, expected)| digest != expected)
            .map(|(name, digest, _)| format!("{name}: {digest}"))
            .collect();
        assert!(
            wrong.is_empty(),
            "signed format changed:\n{}",
            wrong.join("\n")
        );
    }

    /// How a [`Packet`] with each message is serialized, for one fixed instance of each.
    ///
    /// Each value is the SHA-256 of the packet in BCS followed by the packet in JSON with sorted
    /// keys.  BCS writes integers at their full width, fields in order and the position of an enum
    /// variant, but no names.  JSON writes the names.  So a field or a variant added, removed,
    /// renamed or moved changes a value here, and so does a type encoded differently.  Don't update
    /// a value without also changing `WIRE_VERSION`.
    ///
    /// Not caught: an encoding that differs only in a third format, a limit on what is accepted
    /// when reading, and a new variant at the end of an enum.  The matches in `message_name` and
    /// `failure_name` stop compiling for a new `Message` or `DkgFailure`.
    #[test]
    fn packet_encoding_known_answers() {
        fn message_name(msg: &Message) -> &'static str {
            match msg {
                Message::DkgBegin(_) => "DkgBegin",
                Message::DkgPublicShares(_) => "DkgPublicShares",
                Message::DkgPublicSharesDone(_) => "DkgPublicSharesDone",
                Message::DkgPublicSharesDoneAck(_) => "DkgPublicSharesDoneAck",
                Message::DkgPrivateBegin(_) => "DkgPrivateBegin",
                Message::DkgPrivateShares(_) => "DkgPrivateShares",
                Message::DkgPrivateSharesDone(_) => "DkgPrivateSharesDone",
                Message::DkgPrivateSharesDoneAck(_) => "DkgPrivateSharesDoneAck",
                Message::DkgEndBegin(_) => "DkgEndBegin",
                Message::DkgEnd(DkgEnd { status, .. }) => match status {
                    DkgStatus::Success => "DkgEnd, success",
                    DkgStatus::Failure(failure) => failure_name(failure),
                },
                Message::NonceRequest(_) => "NonceRequest",
                Message::NonceResponse(_) => "NonceResponse",
                Message::SignatureShareRequest(_) => "SignatureShareRequest",
                Message::SignatureShareResponse(_) => "SignatureShareResponse",
            }
        }
        fn failure_name(failure: &DkgFailure) -> &'static str {
            match failure {
                DkgFailure::Threshold => "DkgEnd, threshold",
                DkgFailure::BadState => "DkgEnd, bad state",
                DkgFailure::MissingPublicShares(_) => "DkgEnd, missing public shares",
                DkgFailure::BadPublicShares(_) => "DkgEnd, bad public shares",
                DkgFailure::MissingPrivateShares(_) => "DkgEnd, missing private shares",
                DkgFailure::BadPrivateShares(_) => "DkgEnd, bad private shares",
                DkgFailure::PrivateSharesDigestMismatch => "DkgEnd, digest mismatch",
            }
        }
        let dkg_end = |status| {
            Message::DkgEnd(DkgEnd {
                dkg_id: 1,
                signer_id: 2,
                status,
            })
        };
        // One element: BCS and JSON write a set in its iteration order, which is random
        let ids = || HashSet::from_iter([3u32]);
        let nonce_request = |signature_type| {
            Message::NonceRequest(NonceRequest {
                signature_type,
                ..fixed_nonce_request()
            })
        };

        let answers = [
            (
                Message::DkgBegin(DkgBegin {
                    dkg_id: 1,
                    key_dkg_id: None,
                }),
                "ddd04aed0d0215630aa0a459f02111c124b389436c8370e69bf474e7e38f1214",
            ),
            (
                Message::DkgBegin(DkgBegin {
                    dkg_id: 3,
                    key_dkg_id: Some(1),
                }),
                "290fc88f33c627325b3e4b9a1bba39729f4696a24c370f99c4686518a2810fbf",
            ),
            (
                Message::DkgPublicShares(fixed_dkg_public_shares()),
                "a75a6b68f1bd176a606b256fb5616ecae8e71a19dea46aac239aeff1fac028db",
            ),
            (
                Message::DkgPublicSharesDone(DkgPublicSharesDone {
                    dkg_id: 1,
                    signer_ids: vec![0, 1, 2],
                }),
                "a833299e323337b42ace12890e07d99a7deebfd4087387cb79a6e4dee687951c",
            ),
            (
                Message::DkgPublicSharesDoneAck(DkgPublicSharesDoneAck {
                    dkg_id: 1,
                    signer_id: 2,
                    public_shares_digest: [7u8; 32],
                }),
                "09745383f1aa3391139e3864e313a9ebd715e010f63cc55afde975f8e1caf13b",
            ),
            (
                Message::DkgPrivateBegin(fixed_dkg_private_begin()),
                "500cce739296b8a6964b7d51421716ebddbcd808c2e347fb099460b44fd9f468",
            ),
            (
                Message::DkgPrivateShares(fixed_dkg_private_shares()),
                "7b3257577575ad736fb763c80faaf05bb5c89e831e46f40168d5520040628b7d",
            ),
            (
                Message::DkgPrivateSharesDone(DkgPrivateSharesDone {
                    dkg_id: 1,
                    signer_ids: vec![0, 1, 2],
                }),
                "5630fc0473cb8caa3aaf9de1f6918ec6e275aa3ee6003a699b94340ce87b5cea",
            ),
            (
                Message::DkgPrivateSharesDoneAck(DkgPrivateSharesDoneAck {
                    dkg_id: 1,
                    signer_id: 2,
                    private_shares_digest: [7u8; 32],
                }),
                "f92ed51991aec74c5bea7b305c4b1e4ee6b95c5dd72e9b1c1396849e446aa984",
            ),
            (
                Message::DkgEndBegin(fixed_dkg_end_begin()),
                "0326291ad00aeb5757b05204a32ef2314e42dfefda4b1f42c7349027302ea4e3",
            ),
            (
                dkg_end(DkgStatus::Success),
                "4c444cc7feaf6ec5a1a4b83b673336c43901e94c120362cb36b93e1fd779e8b3",
            ),
            (
                dkg_end(DkgStatus::Failure(DkgFailure::Threshold)),
                "9afae35c7481191fd44567a01c150379af5ffce95057150e88dcc9ccfef78cdb",
            ),
            (
                dkg_end(DkgStatus::Failure(DkgFailure::BadState)),
                "3da68ecc2dea6122188ea2c1c524d26e11543d2cf9a62ca70c3f3d9989821e6f",
            ),
            (
                dkg_end(DkgStatus::Failure(DkgFailure::MissingPublicShares(ids()))),
                "92637cb65c0fc257007e9f20c10ce7c819227540ea8fd51d535f93362924ee0b",
            ),
            (
                dkg_end(DkgStatus::Failure(DkgFailure::BadPublicShares(ids()))),
                "bfba1c6b96f4a60bc83b6d97d39168d9405cff439663b76f52499b4b8ed5b0f0",
            ),
            (
                dkg_end(DkgStatus::Failure(DkgFailure::MissingPrivateShares(ids()))),
                "a564af608e09723e7f4953e4397262cb8673e54805da2ff78f75e00bcf992dd2",
            ),
            (
                Message::DkgEnd(fixed_dkg_end()),
                "35ff5623e7ce168c7f5bf764c3167b19700e5c52bfaea45ee0fd278188665825",
            ),
            (
                dkg_end(DkgStatus::Failure(DkgFailure::PrivateSharesDigestMismatch)),
                "f52c6e5515dfd2f2529ac6361d1ba86da487045a304bbac28c27eb4940067a7b",
            ),
            (
                nonce_request(SignatureType::Frost),
                "55876574de8c9dff5e66f9db940c15bdadfbd2b25331eaf236d0daf197bddf17",
            ),
            (
                nonce_request(SignatureType::Schnorr),
                "89051597a35d793dde629c161c98144ae59f5c8145c0290d444aef62dfb3ac47",
            ),
            (
                nonce_request(SignatureType::Taproot(None)),
                "d67a55d0ec6d36b3a03086c683ffa0d35adc98cb23e41a49902b415e837bd625",
            ),
            (
                nonce_request(SignatureType::Taproot(Some([9u8; 32]))),
                "d20d50982673ef3d50160deaf04c5e7ee12c3c087cdb75946b14018d634f8324",
            ),
            (
                Message::NonceResponse(fixed_nonce_response()),
                "6def62d8b04e893c6a5dc47e054945533842e62b716330128fee536e23c3d21c",
            ),
            (
                Message::SignatureShareRequest(fixed_signature_share_request()),
                "1e45aec211902535ea705c53a229b6039073639997aaa36eca1692d405e46e86",
            ),
            (
                Message::SignatureShareResponse(fixed_signature_share_response()),
                "67ea55bce87d719d49ecf6ac8a1cad7bc8a47802134bc6a5ff42ff4a0bfee8eb",
            ),
        ];

        let mut wrong = vec![];
        for (msg, expected) in answers {
            let packet = Packet {
                version: WIRE_VERSION,
                msg,
                sig: vec![8u8; 64],
            };
            let bcs = bcs::to_bytes(&packet).unwrap();
            // Through a `Value`, whose maps are sorted
            let json = serde_json::to_value(&packet).unwrap();
            assert!(bcs::from_bytes::<Packet>(&bcs).unwrap() == packet);
            assert!(serde_json::from_value::<Packet>(json.clone()).unwrap() == packet);

            let mut hasher = Sha256::new();
            hasher.update(&bcs);
            hasher.update(json.to_string());
            let digest = hex::encode(hasher.finalize());
            if digest != expected {
                wrong.push(format!("{}: {digest}", message_name(&packet.msg)));
            }
        }
        assert!(
            wrong.is_empty(),
            "packet encoding changed:\n{}",
            wrong.join("\n")
        );
    }

    #[test]
    fn packet_verify_refuses_another_version() {
        let test_config = TestConfig::default();
        let dkg_begin = DkgBegin {
            dkg_id: 1,
            key_dkg_id: None,
        };
        let packet = Packet {
            version: WIRE_VERSION,
            sig: dkg_begin
                .sign(&test_config.coordinator_private_key)
                .unwrap(),
            msg: Message::DkgBegin(dkg_begin),
        };
        let verify = |packet: &Packet| {
            packet.verify(
                &test_config.public_keys,
                &test_config.coordinator_public_key,
            )
        };
        assert!(verify(&packet));
        for version in [0, WIRE_VERSION - 1, WIRE_VERSION + 1, u32::MAX] {
            assert!(!verify(&Packet {
                version,
                ..packet.clone()
            }));
        }

        // What a release before 16.0.0 sends in a format that names its fields
        let mut json = serde_json::to_value(&packet).unwrap();
        json.as_object_mut().unwrap().remove("version").unwrap();
        let old: Packet = serde_json::from_value(json).unwrap();
        assert_eq!(old.version, 0);
        assert!(!verify(&old));
    }

    /// Two messages with the same fields are told apart by their tags, including the tags that
    /// start with another message's tag
    #[test]
    fn signed_hash_tags_separate_messages() {
        let digests = [
            signed_digest(&DkgPublicSharesDone {
                dkg_id: 1,
                signer_ids: vec![2],
            }),
            signed_digest(&DkgPrivateSharesDone {
                dkg_id: 1,
                signer_ids: vec![2],
            }),
            signed_digest(&DkgPublicSharesDoneAck {
                dkg_id: 1,
                signer_id: 2,
                public_shares_digest: [7u8; 32],
            }),
            signed_digest(&DkgPrivateSharesDoneAck {
                dkg_id: 1,
                signer_id: 2,
                private_shares_digest: [7u8; 32],
            }),
            signed_digest(&fixed_dkg_private_begin()),
            signed_digest(&fixed_dkg_end_begin()),
        ];
        let distinct: HashSet<&String> = digests.iter().collect();
        assert_eq!(distinct.len(), digests.len());
    }

    /// A set or a map gives the same signed hash however it was built
    #[test]
    fn signed_hash_ignores_the_order_a_set_or_map_was_built_in() {
        let ids = [5u32, 1, 9, 3, 7, 2, 8];
        let mut forward = HashSet::new();
        let mut backward = HashSet::with_capacity(1024);
        for id in ids {
            forward.insert(id);
        }
        for id in ids.iter().rev() {
            backward.insert(*id);
        }
        let dkg_end = |signer_ids: HashSet<u32>| DkgEnd {
            dkg_id: 1,
            signer_id: 2,
            status: DkgStatus::Failure(DkgFailure::BadPublicShares(signer_ids)),
        };
        assert_eq!(
            signed_digest(&dkg_end(forward)),
            signed_digest(&dkg_end(backward))
        );

        let mut forward = HashMap::new();
        let mut backward = HashMap::with_capacity(1024);
        for id in ids {
            forward.insert(id, fixed_bad_private_share(id));
        }
        for id in ids.iter().rev() {
            backward.insert(*id, fixed_bad_private_share(*id));
        }
        let dkg_end = |shares: HashMap<u32, BadPrivateShare>| DkgEnd {
            dkg_id: 1,
            signer_id: 2,
            status: DkgStatus::Failure(DkgFailure::BadPrivateShares(shares)),
        };
        assert_eq!(
            signed_digest(&dkg_end(forward)),
            signed_digest(&dkg_end(backward))
        );

        let mut forward = HashMap::new();
        let mut backward = HashMap::with_capacity(1024);
        for id in ids {
            forward.insert(id, vec![id as u8]);
        }
        for id in ids.iter().rev() {
            backward.insert(*id, vec![*id as u8]);
        }
        let private_shares = |shares: HashMap<u32, Vec<u8>>| DkgPrivateShares {
            dkg_id: 1,
            signer_id: 2,
            shares: vec![(3, shares)],
        };
        assert_eq!(
            signed_digest(&private_shares(forward)),
            signed_digest(&private_shares(backward))
        );
    }

    #[test]
    fn signed_hash_covers_every_field_of_dkg_begin() {
        every_change_is_noticed(
            &DkgBegin {
                dkg_id: 3,
                key_dkg_id: Some(1),
            },
            vec![
                ("dkg_id", |m| m.dkg_id += 1),
                ("key_dkg_id", |m| m.key_dkg_id = Some(2)),
                ("whether there is a key", |m| m.key_dkg_id = None),
            ],
        );
    }

    #[test]
    fn signed_hash_covers_every_field_of_dkg_public_shares() {
        every_change_is_noticed(
            &fixed_dkg_public_shares(),
            vec![
                ("dkg_id", |m| m.dkg_id += 1),
                ("signer_id", |m| m.signer_id += 1),
                ("a party ID", |m| m.comms[0].0 += 1),
                ("a commitment's ID", |m| {
                    m.comms[0].1.id.id += Scalar::from(1u32)
                }),
                ("a commitment's proof, R", |m| {
                    m.comms[0].1.id.proof.R = fixed_point(99)
                }),
                ("a commitment's proof, s", |m| {
                    m.comms[0].1.id.proof.s += Scalar::from(1u32)
                }),
                ("a coefficient", |m| m.comms[1].1.poly[1] = fixed_point(99)),
                ("the number of coefficients", |m| {
                    m.comms[1].1.poly.pop();
                }),
                ("which commitment a coefficient belongs to", |m| {
                    let a = m.comms[0].1.poly.pop().unwrap();
                    m.comms[1].1.poly.insert(0, a);
                }),
                ("the order of the commitments", |m| m.comms.swap(0, 1)),
                ("the number of commitments", |m| {
                    m.comms.pop();
                }),
                ("kex_public_key", |m| m.kex_public_key = fixed_point(99)),
                ("kex_proof, R", |m| m.kex_proof.R = fixed_point(99)),
                ("kex_proof, s", |m| m.kex_proof.s += Scalar::from(1u32)),
            ],
        );
    }

    #[test]
    fn signed_hash_covers_every_field_of_the_done_messages() {
        every_change_is_noticed(
            &DkgPublicSharesDone {
                dkg_id: 1,
                signer_ids: vec![0, 1, 2],
            },
            vec![
                ("dkg_id", |m| m.dkg_id += 1),
                ("a signer ID", |m| m.signer_ids[1] += 7),
                ("the order of the signer IDs", |m| m.signer_ids.swap(0, 1)),
                ("the number of signer IDs", |m| {
                    m.signer_ids.pop();
                }),
            ],
        );
        every_change_is_noticed(
            &DkgPublicSharesDoneAck {
                dkg_id: 1,
                signer_id: 2,
                public_shares_digest: [7u8; 32],
            },
            vec![
                ("dkg_id", |m| m.dkg_id += 1),
                ("signer_id", |m| m.signer_id += 1),
                ("public_shares_digest", |m| m.public_shares_digest[31] ^= 1),
            ],
        );
        every_change_is_noticed(
            &DkgPrivateSharesDone {
                dkg_id: 1,
                signer_ids: vec![0, 1, 2],
            },
            vec![
                ("dkg_id", |m| m.dkg_id += 1),
                ("a signer ID", |m| m.signer_ids[1] += 7),
                ("the order of the signer IDs", |m| m.signer_ids.swap(0, 1)),
                ("the number of signer IDs", |m| {
                    m.signer_ids.pop();
                }),
            ],
        );
        every_change_is_noticed(
            &DkgPrivateSharesDoneAck {
                dkg_id: 1,
                signer_id: 2,
                private_shares_digest: [7u8; 32],
            },
            vec![
                ("dkg_id", |m| m.dkg_id += 1),
                ("signer_id", |m| m.signer_id += 1),
                ("private_shares_digest", |m| {
                    m.private_shares_digest[31] ^= 1
                }),
            ],
        );
    }

    #[test]
    fn signed_hash_covers_every_field_of_dkg_private_begin() {
        every_change_is_noticed(
            &fixed_dkg_private_begin(),
            vec![
                ("dkg_id", |m| m.dkg_id += 1),
                ("a signer ID", |m| m.signer_ids[1] += 7),
                ("the number of signer IDs", |m| {
                    m.signer_ids.pop();
                }),
                ("a key ID", |m| m.key_ids[1] += 7),
                ("the number of key IDs", |m| {
                    m.key_ids.pop();
                }),
                ("where signer_ids ends and key_ids begins", |m| {
                    let id = m.signer_ids.pop().unwrap();
                    m.key_ids.insert(0, id);
                }),
                (
                    "where signer_ids ends and key_ids begins, the other way",
                    |m| {
                        let id = m.key_ids.remove(0);
                        m.signer_ids.push(id);
                    },
                ),
                ("public_shares_digest", |m| m.public_shares_digest[0] ^= 1),
            ],
        );
    }

    #[test]
    fn signed_hash_covers_every_field_of_dkg_private_shares() {
        every_change_is_noticed(
            &fixed_dkg_private_shares(),
            vec![
                ("dkg_id", |m| m.dkg_id += 1),
                ("signer_id", |m| m.signer_id += 1),
                ("a source party ID", |m| m.shares[0].0 += 7),
                ("a destination key ID", |m| {
                    let share = m.shares[0].1.remove(&2).unwrap();
                    m.shares[0].1.insert(9, share);
                }),
                ("a byte of a share", |m| {
                    m.shares[0].1.get_mut(&1).unwrap()[0] ^= 1
                }),
                ("the length of a share", |m| {
                    m.shares[0].1.get_mut(&1).unwrap().pop();
                }),
                ("the number of shares from a party", |m| {
                    m.shares[0].1.remove(&2);
                }),
                ("which party a share is from", |m| {
                    let share = m.shares[0].1.remove(&2).unwrap();
                    m.shares[1].1.insert(2, share);
                }),
                ("the order of the parties", |m| m.shares.swap(0, 1)),
                ("the number of parties", |m| {
                    m.shares.pop();
                }),
            ],
        );
    }

    #[test]
    fn signed_hash_covers_every_field_of_dkg_end_begin() {
        every_change_is_noticed(
            &fixed_dkg_end_begin(),
            vec![
                ("dkg_id", |m| m.dkg_id += 1),
                ("a signer ID", |m| m.signer_ids[1] += 7),
                ("the number of signer IDs", |m| {
                    m.signer_ids.pop();
                }),
                ("a key ID", |m| m.key_ids[1] += 7),
                ("the number of key IDs", |m| {
                    m.key_ids.pop();
                }),
                ("where signer_ids ends and key_ids begins", |m| {
                    let id = m.signer_ids.pop().unwrap();
                    m.key_ids.insert(0, id);
                }),
                (
                    "where signer_ids ends and key_ids begins, the other way",
                    |m| {
                        let id = m.key_ids.remove(0);
                        m.signer_ids.push(id);
                    },
                ),
                ("private_shares_digest", |m| m.private_shares_digest[0] ^= 1),
            ],
        );
    }

    #[test]
    fn signed_hash_covers_every_field_of_dkg_end() {
        every_change_is_noticed(
            &fixed_dkg_end(),
            vec![
                ("dkg_id", |m| m.dkg_id += 1),
                ("signer_id", |m| m.signer_id += 1),
                ("status, to success", |m| m.status = DkgStatus::Success),
                ("status, to another failure", |m| {
                    m.status = DkgStatus::Failure(DkgFailure::Threshold)
                }),
                ("which signer a bad private share is from", |m| {
                    let DkgStatus::Failure(DkgFailure::BadPrivateShares(shares)) = &mut m.status
                    else {
                        panic!("the fixed DkgEnd reports bad private shares");
                    };
                    let share = shares.remove(&3).unwrap();
                    shares.insert(9, share);
                }),
                ("the number of bad private shares", |m| {
                    let DkgStatus::Failure(DkgFailure::BadPrivateShares(shares)) = &mut m.status
                    else {
                        panic!("the fixed DkgEnd reports bad private shares");
                    };
                    shares.remove(&3);
                }),
                ("a bad private share's shared key", |m| {
                    let DkgStatus::Failure(DkgFailure::BadPrivateShares(shares)) = &mut m.status
                    else {
                        panic!("the fixed DkgEnd reports bad private shares");
                    };
                    shares.get_mut(&3).unwrap().shared_key = fixed_point(99);
                }),
                ("a bad private share's proof, R", |m| {
                    let DkgStatus::Failure(DkgFailure::BadPrivateShares(shares)) = &mut m.status
                    else {
                        panic!("the fixed DkgEnd reports bad private shares");
                    };
                    shares.get_mut(&3).unwrap().tuple_proof.R = fixed_point(99);
                }),
                ("a bad private share's proof, rB", |m| {
                    let DkgStatus::Failure(DkgFailure::BadPrivateShares(shares)) = &mut m.status
                    else {
                        panic!("the fixed DkgEnd reports bad private shares");
                    };
                    shares.get_mut(&3).unwrap().tuple_proof.rB = fixed_point(99);
                }),
                ("a bad private share's proof, z", |m| {
                    let DkgStatus::Failure(DkgFailure::BadPrivateShares(shares)) = &mut m.status
                    else {
                        panic!("the fixed DkgEnd reports bad private shares");
                    };
                    shares.get_mut(&3).unwrap().tuple_proof.z += Scalar::from(1u32);
                }),
            ],
        );

        // A success can't be turned into any failure, and no status has the signed hash of another
        let signer_ids = HashSet::from_iter([1u32, 2]);
        let statuses = [
            DkgStatus::Success,
            DkgStatus::Failure(DkgFailure::Threshold),
            DkgStatus::Failure(DkgFailure::BadState),
            DkgStatus::Failure(DkgFailure::MissingPublicShares(signer_ids.clone())),
            DkgStatus::Failure(DkgFailure::BadPublicShares(signer_ids.clone())),
            DkgStatus::Failure(DkgFailure::MissingPrivateShares(signer_ids.clone())),
            DkgStatus::Failure(DkgFailure::MissingPublicShares(HashSet::from_iter([1u32]))),
            DkgStatus::Failure(DkgFailure::MissingPublicShares(HashSet::new())),
            DkgStatus::Failure(DkgFailure::BadPrivateShares(HashMap::new())),
            DkgStatus::Failure(DkgFailure::BadPrivateShares(HashMap::from_iter([(
                1,
                fixed_bad_private_share(40),
            )]))),
            DkgStatus::Failure(DkgFailure::PrivateSharesDigestMismatch),
        ];
        let digests: HashSet<String> = statuses
            .iter()
            .map(|status| {
                signed_digest(&DkgEnd {
                    dkg_id: 1,
                    signer_id: 2,
                    status: status.clone(),
                })
            })
            .collect();
        assert_eq!(digests.len(), statuses.len());
    }

    #[test]
    fn signed_hash_covers_every_field_of_nonce_request() {
        every_change_is_noticed(
            &fixed_nonce_request(),
            vec![
                ("dkg_id", |m| m.dkg_id += 1),
                ("sign_id", |m| m.sign_id += 1),
                ("sign_iter_id", |m| m.sign_iter_id += 1),
                ("a byte of the message", |m| m.message[0] ^= 1),
                ("the length of the message", |m| {
                    m.message.pop();
                }),
                ("signature_type, to FROST", |m| {
                    m.signature_type = SignatureType::Frost
                }),
                ("signature_type, to Schnorr", |m| {
                    m.signature_type = SignatureType::Schnorr
                }),
                ("signature_type, to Taproot with no merkle root", |m| {
                    m.signature_type = SignatureType::Taproot(None)
                }),
                ("the merkle root", |m| {
                    m.signature_type = SignatureType::Taproot(Some([8u8; 32]))
                }),
            ],
        );

        // The end of the message can't be read as a merkle root
        let mut with_root = fixed_nonce_request();
        with_root.signature_type = SignatureType::Taproot(Some([9u8; 32]));
        let mut without_root = fixed_nonce_request();
        without_root.signature_type = SignatureType::Taproot(None);
        without_root.message.extend([9u8; 32]);
        assert_ne!(signed_digest(&with_root), signed_digest(&without_root));
    }

    #[test]
    fn signed_hash_covers_every_field_of_nonce_response() {
        every_change_is_noticed(
            &fixed_nonce_response(),
            vec![
                ("dkg_id", |m| m.dkg_id += 1),
                ("sign_id", |m| m.sign_id += 1),
                ("sign_iter_id", |m| m.sign_iter_id += 1),
                ("signer_id", |m| m.signer_id += 1),
                ("a key ID", |m| m.key_ids[1] += 7),
                ("the number of key IDs", |m| {
                    m.key_ids.pop();
                }),
                ("a nonce, D", |m| m.nonces[0].D = fixed_point(99)),
                ("a nonce, E", |m| m.nonces[1].E = fixed_point(99)),
                ("the order of the nonces", |m| m.nonces.swap(0, 1)),
                ("the number of nonces", |m| {
                    m.nonces.pop();
                }),
                ("a byte of the message", |m| m.message[0] ^= 1),
                ("the length of the message", |m| {
                    m.message.pop();
                }),
            ],
        );
    }

    #[test]
    fn signed_hash_covers_every_field_of_signature_share_request() {
        every_change_is_noticed(
            &fixed_signature_share_request(),
            vec![
                ("dkg_id", |m| m.dkg_id += 1),
                ("sign_id", |m| m.sign_id += 1),
                ("sign_iter_id", |m| m.sign_iter_id += 1),
                ("a field of a nonce response", |m| {
                    m.nonce_responses[0].sign_iter_id += 1
                }),
                ("a nonce in a nonce response", |m| {
                    m.nonce_responses[0].nonces[0].D = fixed_point(99)
                }),
                ("the number of nonce responses", |m| {
                    m.nonce_responses.pop();
                }),
                ("a nonce response sent twice", |m| {
                    let response = m.nonce_responses[0].clone();
                    m.nonce_responses.push(response);
                }),
                ("a byte of the message", |m| m.message[0] ^= 1),
                ("the length of the message", |m| {
                    m.message.pop();
                }),
                ("signature_type", |m| {
                    m.signature_type = SignatureType::Taproot(None)
                }),
            ],
        );
    }

    #[test]
    fn signed_hash_covers_every_field_of_signature_share_response() {
        every_change_is_noticed(
            &fixed_signature_share_response(),
            vec![
                ("dkg_id", |m| m.dkg_id += 1),
                ("sign_id", |m| m.sign_id += 1),
                ("sign_iter_id", |m| m.sign_iter_id += 1),
                ("signer_id", |m| m.signer_id += 1),
                ("a share's party ID", |m| m.signature_shares[0].id += 7),
                ("a share's z_i", |m| {
                    m.signature_shares[0].z_i += Scalar::from(1u32)
                }),
                ("a share's key ID", |m| {
                    m.signature_shares[0].key_ids[1] += 7
                }),
                ("the number of a share's key IDs", |m| {
                    m.signature_shares[0].key_ids.pop();
                }),
                ("the order of the shares", |m| m.signature_shares.swap(0, 1)),
                ("the number of shares", |m| {
                    m.signature_shares.pop();
                }),
            ],
        );
    }

    /// The challenge of the key exchange proof covers everything it is given
    #[test]
    fn kex_challenge_covers_every_input() {
        let shares = fixed_dkg_public_shares();
        let challenge = |shares: &DkgPublicShares| {
            DkgPublicShares::kex_challenge(
                &shares.kex_proof.R,
                shares.dkg_id,
                shares.signer_id,
                &shares.comms,
                &shares.kex_public_key,
            )
        };
        let changes: Vec<Change<DkgPublicShares>> = vec![
            ("R", |m| m.kex_proof.R = fixed_point(99)),
            ("dkg_id", |m| m.dkg_id += 1),
            ("signer_id", |m| m.signer_id += 1),
            ("kex_public_key", |m| m.kex_public_key = fixed_point(99)),
            ("a party ID", |m| m.comms[0].0 += 1),
            ("a commitment's ID", |m| {
                m.comms[0].1.id.id += Scalar::from(1u32)
            }),
            ("a commitment's proof", |m| {
                m.comms[0].1.id.proof.s += Scalar::from(1u32)
            }),
            ("a coefficient", |m| m.comms[1].1.poly[1] = fixed_point(99)),
            ("which commitment a coefficient belongs to", |m| {
                let a = m.comms[0].1.poly.pop().unwrap();
                m.comms[1].1.poly.insert(0, a);
            }),
            ("the number of commitments", |m| {
                m.comms.pop();
            }),
        ];
        for (what, change) in changes {
            let mut changed = shares.clone();
            change(&mut changed);
            assert_ne!(
                challenge(&shares),
                challenge(&changed),
                "the challenge is the same after a change to {what}"
            );
        }
    }
}
