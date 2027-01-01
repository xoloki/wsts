use core::iter::zip;
use num_traits::{One, Zero};
use sha2::{Digest, Sha256};

use crate::{
    common::PublicNonce,
    curve::{
        ecdsa,
        point::{Compressed, Error as PointError, Point, G},
        scalar::Scalar,
    },
    errors::NonceError,
    util::{expand_to_scalar, hash_to_scalar},
};

#[allow(non_snake_case)]
/// Compute the group commitment from the list of PartyIDs and nonce commitments using XMD-based expansion.
pub fn group_commitment(commitment_list: &[(Scalar, PublicNonce)]) -> Scalar {
    let prefix = b"WSTS/group_commitment";

    let mut buf = Vec::new();
    for (id, public_nonce) in commitment_list {
        buf.extend_from_slice(&id.to_bytes());
        buf.extend_from_slice(public_nonce.D.compress().as_bytes());
        buf.extend_from_slice(public_nonce.E.compress().as_bytes());
    }

    expand_to_scalar(&buf, prefix)
        .expect("FATAL: DST is less than 256 bytes so operation should not fail")
}

#[allow(non_snake_case)]
/// Compute the group commitment from the list of PartyIDs and nonce commitments using XMD-based expansion.
pub fn group_commitment_compressed(commitment_list: &[(Scalar, Compressed, Compressed)]) -> Scalar {
    let prefix = b"WSTS/group_commitment";

    let mut buf = Vec::new();
    for (id, hiding_commitment, binding_commitment) in commitment_list {
        buf.extend_from_slice(&id.to_bytes());
        buf.extend_from_slice(hiding_commitment.as_bytes());
        buf.extend_from_slice(binding_commitment.as_bytes());
    }

    expand_to_scalar(&buf, prefix)
        .expect("FATAL: DST is less than 256 bytes so operation should not fail")
}

#[allow(non_snake_case)]
/// Compute a binding value from the party ID, public nonces, and signed message using XMD-based expansion.
pub fn binding(
    id: &Scalar,
    group_public_key: Point,
    commitment_list: &[(Scalar, PublicNonce)],
    msg: &[u8],
) -> Scalar {
    let prefix = b"WSTS/binding";
    let encoded_group_commitment = group_commitment(commitment_list);

    let mut buf = Vec::new();
    buf.extend_from_slice(&id.to_bytes());
    buf.extend_from_slice(group_public_key.compress().as_bytes());
    buf.extend_from_slice(msg);
    buf.extend_from_slice(&encoded_group_commitment.to_bytes());

    expand_to_scalar(&buf, prefix)
        .expect("FATAL: DST is less than 256 bytes so operation should not fail")
}

#[allow(non_snake_case)]
/// Compute a binding value from the party ID, public nonces, and signed message using XMD-based expansion.
pub fn binding_compressed(
    id: &Scalar,
    group_public_key: Point,
    commitment_list: &[(Scalar, Compressed, Compressed)],
    msg: &[u8],
) -> Scalar {
    let prefix = b"WSTS/binding";
    let encoded_group_commitment = group_commitment_compressed(commitment_list);

    let mut buf = Vec::new();
    buf.extend_from_slice(&id.to_bytes());
    buf.extend_from_slice(group_public_key.compress().as_bytes());
    buf.extend_from_slice(msg);
    buf.extend_from_slice(&encoded_group_commitment.to_bytes());

    expand_to_scalar(&buf, prefix)
        .expect("FATAL: DST is less than 256 bytes so operation should not fail")
}

#[allow(non_snake_case)]
/// Compute the schnorr challenge from the public key, aggregated commitments, and the signed message using XMD-based expansion.
pub fn challenge(publicKey: &Point, R: &Point, msg: &[u8]) -> Scalar {
    let tag = "BIP0340/challenge";

    let mut hasher = tagged_hash(tag);

    hasher.update(R.x().to_bytes());
    hasher.update(publicKey.x().to_bytes());
    hasher.update(msg);

    hash_to_scalar(&mut hasher)
}

/// Compute the Lagrange interpolation value
pub fn lambda(i: u32, key_ids: &[u32]) -> Scalar {
    let mut lambda = Scalar::one();
    let i_scalar = id(i);
    for j in key_ids {
        if i != *j {
            let j_scalar = id(*j);
            lambda *= j_scalar / (j_scalar - i_scalar);
        }
    }
    lambda
}

/// Check that there is exactly one nonce for each party.  A nonce is paired with a party by its
/// position, so with any other number some would be left out, or paired with the wrong party.
fn check_nonce_count(party_ids: &[u32], nonces: &[PublicNonce]) -> Result<(), NonceError> {
    if party_ids.len() == nonces.len() {
        Ok(())
    } else {
        Err(NonceError::BadCount(party_ids.len(), nonces.len()))
    }
}

/// The list of parties and their nonces that the binding values commit to
pub(crate) fn commitment_list(
    party_ids: &[u32],
    nonces: &[PublicNonce],
) -> Result<Vec<(Scalar, PublicNonce)>, NonceError> {
    check_nonce_count(party_ids, nonces)?;
    Ok(party_ids
        .iter()
        .zip(nonces)
        .map(|(i, nonce)| (id(*i), nonce.clone()))
        .collect())
}

// Is this the best way to return these values?
#[allow(non_snake_case)]
/// Compute the intermediate values used in both the parties and the aggregator.  `nonces` must
/// hold one nonce for each of `party_ids`, in the same order.
pub fn intermediate(
    msg: &[u8],
    group_key: Point,
    party_ids: &[u32],
    nonces: &[PublicNonce],
) -> Result<(Vec<Point>, Point), NonceError> {
    let commitment_list = commitment_list(party_ids, nonces)?;
    let rhos: Vec<Scalar> = party_ids
        .iter()
        .map(|i| binding(&id(*i), group_key, &commitment_list, msg))
        .collect();
    let R_vec: Vec<Point> = zip(nonces, rhos)
        .map(|(nonce, rho)| nonce.D + rho * nonce.E)
        .collect();

    let R = R_vec.iter().fold(Point::zero(), |R, &R_i| R + R_i);
    Ok((R_vec, R))
}

#[allow(non_snake_case)]
/// Compute the aggregate nonce.  `nonces` must hold one nonce for each of `party_ids`, in the same
/// order.
pub fn aggregate_nonce(
    msg: &[u8],
    group_key: Point,
    party_ids: &[u32],
    nonces: &[PublicNonce],
) -> Result<Point, NonceError> {
    // With more IDs than nonces the multi-exponentiation below would be handed more scalars than
    // points and index out of bounds inside a C callback that cannot unwind, aborting the process
    check_nonce_count(party_ids, nonces)?;
    let commitment_list: Vec<(Scalar, Compressed, Compressed)> = party_ids
        .iter()
        .zip(nonces)
        .map(|(id, nonce)| (Scalar::from(*id), nonce.D.compress(), nonce.E.compress()))
        .collect();
    let scalars: Vec<Scalar> = party_ids
        .iter()
        .flat_map(|&i| {
            [
                Scalar::from(1),
                binding_compressed(&id(i), group_key, &commitment_list, msg),
            ]
        })
        .collect();
    let points: Vec<Point> = nonces.iter().flat_map(|nonce| [nonce.D, nonce.E]).collect();

    Ok(Point::multimult(scalars, points)?)
}

/// Compute a one-based Scalar from a zero-based integer
pub fn id(i: u32) -> Scalar {
    Scalar::from(i)
}

/// Evaluate the public polynomial `f` at scalar `x` using multi-exponentiation
#[allow(clippy::ptr_arg)]
pub fn poly(x: &Scalar, f: &Vec<Point>) -> Result<Point, PointError> {
    let mut s = Vec::with_capacity(f.len());
    let mut pow = Scalar::one();
    for _ in 0..f.len() {
        s.push(pow);
        pow *= x;
    }

    Point::multimult(s, f.clone())
}

/// Create a BIP340 compliant tagged hash by double hashing the tag
pub fn tagged_hash(tag: &str) -> Sha256 {
    let mut hasher = Sha256::new();
    let mut tag_hasher = Sha256::new();

    tag_hasher.update(tag.as_bytes());
    let tag_hash = tag_hasher.finalize();

    hasher.update(tag_hash);
    hasher.update(tag_hash);

    hasher
}

/// Create a BIP341 compliant taproot tweak from a public key and merkle root
pub fn tweak(public_key: &Point, merkle_root: Option<[u8; 32]>) -> Scalar {
    let mut hasher = tagged_hash("TapTweak");

    hasher.update(public_key.x().to_bytes());
    if let Some(root) = merkle_root {
        hasher.update(root);
    }

    hash_to_scalar(&mut hasher)
}

/// Create a BIP341 compliant taproot tweak from a public key and merkle root
pub fn tweaked_public_key(public_key: &Point, merkle_root: Option<[u8; 32]>) -> Point {
    tweaked_public_key_from_tweak(public_key, tweak(public_key, merkle_root))
}

/// Create a BIP341 compliant taproot tweak from a public key and a pre-calculated tweak
///
/// BIP341 tweaks the point with the same x coordinate and an even y.  That is `public_key` or its
/// negation, so there is no need to lift the x coordinate, which fails for the point at infinity.
pub fn tweaked_public_key_from_tweak(public_key: &Point, tweak: Scalar) -> Point {
    let even = if public_key.has_even_y() {
        *public_key
    } else {
        -*public_key
    };
    even + tweak * G
}

/// Create a taproot style merkle root from the serialized script data
pub fn merkle_root(data: &[u8]) -> [u8; 32] {
    let mut hasher = tagged_hash("TapLeaf");

    hasher.update(data);

    hasher.finalize().into()
}

/// Get a Point from an ecdsa::PublicKey
pub fn point(key: &ecdsa::PublicKey) -> Result<Point, PointError> {
    let compressed = Compressed::from(key.to_bytes());
    // this should not fail as long as the public key above was valid
    Point::try_from(&compressed)
}

#[cfg(test)]
mod test {
    use super::*;
    use crate::{common::Nonce, util::create_rng};

    /// There must be one nonce for each party: with any other number neither function computes
    /// anything, and with the right one they agree
    #[test]
    #[allow(non_snake_case)]
    fn one_nonce_for_each_party() {
        let mut rng = create_rng();
        let secret = Scalar::random(&mut rng);
        let group_key = Scalar::random(&mut rng) * G;
        let nonces: Vec<PublicNonce> = (0..4)
            .map(|_| PublicNonce::from(Nonce::random(&secret, &mut rng)))
            .collect();
        let party_ids = [1, 2, 5];
        for count in [0, 2, 4] {
            let nonces = &nonces[..count];
            let expected = NonceError::BadCount(3, count);
            let result = intermediate(b"msg", group_key, &party_ids, nonces);
            assert_eq!(result, Err(expected.clone()));
            let result = aggregate_nonce(b"msg", group_key, &party_ids, nonces);
            assert_eq!(result, Err(expected));
        }
        let nonces = &nonces[..3];
        let (Rs, R) = intermediate(b"msg", group_key, &party_ids, nonces).unwrap();
        assert_eq!(Rs.len(), 3);
        assert_eq!(
            aggregate_nonce(b"msg", group_key, &party_ids, nonces),
            Ok(R)
        );
    }

    /// The tweaked key is the one BIP341 defines by lifting the x coordinate
    #[test]
    fn tweaked_public_key_lifts_x() {
        let mut rng = create_rng();
        let tweak = Scalar::random(&mut rng);
        let point = Point::from(Scalar::random(&mut rng));
        assert_ne!(point.has_even_y(), (-point).has_even_y());
        for point in [point, -point] {
            assert_eq!(
                tweaked_public_key_from_tweak(&point, tweak),
                Point::lift_x(&point.x()).unwrap() + tweak * G
            );
        }

        // The point at infinity has no x coordinate to lift
        assert!(Point::lift_x(&Point::zero().x()).is_err());
        assert_eq!(
            tweaked_public_key_from_tweak(&Point::zero(), tweak),
            tweak * G
        );
    }
}
