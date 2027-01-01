use core::{cmp::PartialEq, fmt::Debug};
use hashbrown::{HashMap, HashSet};
use polynomial::Polynomial;
use rand_core::{CryptoRng, RngCore};
use serde::{Deserialize, Serialize};
use std::fmt;

use crate::{
    common::{MerkleRoot, Nonce, PolyCommitment, PublicNonce, Signature, SignatureShare},
    curve::{point::Point, scalar::Scalar},
    errors::{AggregatorError, DkgError, LoadError, NonceError, SigningError},
    taproot::SchnorrProof,
};

#[derive(Clone, Deserialize, Serialize, PartialEq)]
/// The saved state required to reconstruct a party
///
/// This includes the party's current private nonce.  A party loaded from it signs with that nonce
/// until `gen_nonces` is called.  So loading a state whose nonce has already been signed with, or
/// signing with two parties loaded from one state, uses the nonce twice.  Signature shares made
/// with one nonce for different signing requests can reveal the party's private keys.
pub struct PartyState {
    /// The party's private polynomial
    pub polynomial: Option<Polynomial<Scalar>>,
    /// The key IDS and associate private keys for this party
    pub private_keys: Vec<(u32, Scalar)>,
    /// The nonce being used by this party
    pub nonce: Nonce,
}

impl fmt::Debug for PartyState {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PartyState").finish_non_exhaustive()
    }
}

#[derive(Clone, Debug, Deserialize, Serialize, PartialEq)]
/// The saved state required to reconstruct a signer
pub struct SignerState {
    /// The signer ID
    pub id: u32,
    /// The key IDs this signer controls
    pub key_ids: Vec<u32>,
    /// The total number of keys
    pub num_keys: u32,
    /// The total number of parties
    pub num_parties: u32,
    /// The threshold for signing
    pub threshold: u32,
    /// The aggregate group public key
    pub group_key: Point,
    /// The party IDs and associated state for this signer
    pub parties: Vec<(u32, PartyState)>,
}

/// A trait which provides a common `Signer` interface for `v1` and `v2`
pub trait Signer: Clone + Debug + PartialEq {
    /// Create a new `Signer`
    ///
    /// # Panics
    ///
    /// Panics if `threshold` is zero.
    fn new<RNG: RngCore + CryptoRng>(
        party_id: u32,
        key_ids: &[u32],
        num_signers: u32,
        num_keys: u32,
        threshold: u32,
        rng: &mut RNG,
    ) -> Self;

    /// Load a signer from the previously saved `state`
    ///
    /// The loaded signer holds the nonces it had when the state was saved; see [`PartyState`].
    ///
    /// Returns an error if the state could not have been saved by a signer of this version.
    fn load(state: &SignerState) -> Result<Self, LoadError>;

    /// Save the state required to reconstruct the party
    fn save(&self) -> SignerState;

    /// Get the signer ID for this signer
    fn get_id(&self) -> u32;

    /// Get all key IDs for this signer
    fn get_key_ids(&self) -> Vec<u32>;

    /// Get the total number of parties
    fn get_num_parties(&self) -> u32;

    /// Get all poly commitments for this signer and the passed context
    fn get_poly_commitments<RNG: RngCore + CryptoRng>(
        &self,
        ctx: &[u8],
        rng: &mut RNG,
    ) -> Vec<PolyCommitment>;

    /// Reset all polynomials for this signer
    fn reset_polys<RNG: RngCore + CryptoRng>(&mut self, rng: &mut RNG);

    /// Clear all polynomials for this signer
    fn clear_polys(&mut self);

    /// Get all private shares for this signer
    fn get_shares(&self) -> HashMap<u32, HashMap<u32, Scalar>>;

    /// Compute all secrets for this signer.  The parties in `polys` are the group: `shares` from
    /// a party with no commitment in `polys` must be ignored, not summed.
    fn compute_secrets(
        &mut self,
        shares: &HashMap<u32, HashMap<u32, Scalar>>,
        polys: &HashMap<u32, PolyCommitment>,
        ctx: &[u8],
    ) -> Result<(), HashMap<u32, DkgError>>;

    /// Generate all nonces for this signer
    fn gen_nonces<RNG: RngCore + CryptoRng>(
        &mut self,
        secret_key: &Scalar,
        rng: &mut RNG,
    ) -> Vec<PublicNonce>;

    /// Compute intermediate values
    fn compute_intermediate(
        &self,
        msg: &[u8],
        signer_ids: &[u32],
        key_ids: &[u32],
        nonces: &[PublicNonce],
    ) -> Result<(Vec<Point>, Point), NonceError>;

    /// The parties that the nonces of the signer `signer_id`, with the keys `key_ids`, are for, in
    /// the order the nonces are sent.  A signer sends exactly one nonce for each.
    fn nonce_party_ids(signer_id: u32, key_ids: &[u32]) -> Vec<u32>;

    /// Validate that signer_id owns party_id
    fn validate_party_id(
        signer_id: u32,
        party_id: u32,
        signer_key_ids: &HashMap<u32, HashSet<u32>>,
    ) -> bool;

    /// Sign `msg` using all this signer's keys.  This and the other signing functions fail if
    /// `nonces` does not hold exactly one nonce for each party.
    fn sign(
        &self,
        msg: &[u8],
        signer_ids: &[u32],
        key_ids: &[u32],
        nonces: &[PublicNonce],
    ) -> Result<Vec<SignatureShare>, SigningError>;

    /// Sign `msg` using all this signer's keys
    fn sign_schnorr(
        &self,
        msg: &[u8],
        signer_ids: &[u32],
        key_ids: &[u32],
        nonces: &[PublicNonce],
    ) -> Result<Vec<SignatureShare>, SigningError>;

    /// Sign `msg` using all this signer's keys and a tweaked public key
    fn sign_taproot(
        &self,
        msg: &[u8],
        signer_ids: &[u32],
        key_ids: &[u32],
        nonces: &[PublicNonce],
        merkle_root: Option<MerkleRoot>,
    ) -> Result<Vec<SignatureShare>, SigningError>;
}

/// A trait which provides a common `Aggregator` interface for `v1` and `v2`
pub trait Aggregator: Clone + Debug + PartialEq {
    /// Construct an Aggregator with the passed parameters
    fn new(num_keys: u32, threshold: u32) -> Self;

    /// Check that the signer `signer_id` owns the party `party_id`, by the same rule as
    /// `Signer::validate_party_id`.  The coordinators use this to refuse a commitment sent for
    /// someone else's party.
    fn signer_owns_party(
        signer_id: u32,
        party_id: u32,
        signer_key_ids: &HashMap<u32, HashSet<u32>>,
    ) -> bool;

    /// The parties that a signer's nonces are for, by the same rule as `Signer::nonce_party_ids`.
    /// The coordinators use this to refuse a response with any other number of nonces.
    fn nonce_party_ids(signer_id: u32, key_ids: &[u32]) -> Vec<u32>;

    /// Initialize an Aggregator with the passed polynomial commitments, each of which must have
    /// as many coefficients as the threshold
    fn init(&mut self, poly_comms: &HashMap<u32, PolyCommitment>) -> Result<(), AggregatorError>;

    /// Check and aggregate the signature shares into a FROST `Signature`
    fn sign(
        &mut self,
        msg: &[u8],
        nonces: &[PublicNonce],
        sig_shares: &[SignatureShare],
        key_ids: &[u32],
    ) -> Result<Signature, AggregatorError>;

    /// Check and aggregate the signature shares into a BIP-340 `SchnorrProof`.
    /// <https://github.com/bitcoin/bips/blob/master/bip-0340.mediawiki>
    fn sign_schnorr(
        &mut self,
        msg: &[u8],
        nonces: &[PublicNonce],
        sig_shares: &[SignatureShare],
        key_ids: &[u32],
    ) -> Result<SchnorrProof, AggregatorError>;

    /// Check and aggregate the signature shares into a BIP-340 `SchnorrProof` with BIP-341 key tweaks
    /// <https://github.com/bitcoin/bips/blob/master/bip-0340.mediawiki>
    /// <https://github.com/bitcoin/bips/blob/master/bip-0341.mediawiki>
    fn sign_taproot(
        &mut self,
        msg: &[u8],
        nonces: &[PublicNonce],
        sig_shares: &[SignatureShare],
        key_ids: &[u32],
        merkle_root: Option<MerkleRoot>,
    ) -> Result<SchnorrProof, AggregatorError>;
}

/// Helper functions for tests
#[cfg(any(test, feature = "testing"))]
pub mod test_helpers {
    use hashbrown::HashMap;
    use rand_core::{CryptoRng, RngCore};

    use crate::{
        common::PolyCommitment,
        errors::{AggregatorError, DkgError, NonceError, SigningError},
        traits::Scalar,
        util::create_rng,
    };

    /// Run DKG on the passed signers
    pub fn dkg<RNG: RngCore + CryptoRng, Signer: super::Signer>(
        signers: &mut [Signer],
        rng: &mut RNG,
    ) -> Result<HashMap<u32, PolyCommitment>, HashMap<u32, DkgError>> {
        let ctx = 0u64.to_be_bytes();
        let public_shares: HashMap<u32, PolyCommitment> = signers
            .iter()
            .flat_map(|s| s.get_poly_commitments(&ctx, rng))
            .map(|comm| (comm.id.id.get_u32(), comm))
            .collect();
        let mut private_shares = HashMap::new();

        for signer in signers.iter() {
            for (signer_id, signer_shares) in signer.get_shares() {
                private_shares.insert(signer_id, signer_shares);
            }
        }

        let mut secret_errors = HashMap::new();
        for signer in signers.iter_mut() {
            if let Err(signer_secret_errors) =
                signer.compute_secrets(&private_shares, &public_shares, &ctx)
            {
                secret_errors.extend(signer_secret_errors);
            }
        }

        if secret_errors.is_empty() {
            Ok(public_shares)
        } else {
            Err(secret_errors)
        }
    }

    /// Remove the provided key ids from the list of private shares and execute compute secrets
    fn compute_secrets_missing_private_shares<RNG: RngCore + CryptoRng, Signer: super::Signer>(
        signers: &mut [Signer],
        rng: &mut RNG,
        missing_key_ids: &[u32],
    ) -> Result<HashMap<u32, PolyCommitment>, HashMap<u32, DkgError>> {
        assert!(
            !missing_key_ids.is_empty(),
            "Cannot run a missing shares test without specificying at least one missing key id"
        );
        let ctx = 0u64.to_be_bytes();
        let polys: HashMap<u32, PolyCommitment> = signers
            .iter()
            .flat_map(|s| s.get_poly_commitments(&ctx, rng))
            .map(|comm| (comm.id.id.get_u32(), comm))
            .collect();
        let mut private_shares = HashMap::new();

        for signer in signers.iter() {
            for (signer_id, mut signer_shares) in signer.get_shares() {
                for key_id in missing_key_ids {
                    if signer.get_key_ids().contains(key_id) {
                        signer_shares.remove(key_id);
                    }
                }
                private_shares.insert(signer_id, signer_shares);
            }
        }

        let mut secret_errors = HashMap::new();
        for signer in signers.iter_mut() {
            if let Err(signer_secret_errors) = signer.compute_secrets(&private_shares, &polys, &ctx)
            {
                secret_errors.extend(signer_secret_errors);
            }
        }

        if secret_errors.is_empty() {
            Ok(polys)
        } else {
            Err(secret_errors)
        }
    }

    #[allow(non_snake_case)]
    /// Run compute secrets test to trigger MissingPrivateShares code path
    pub fn run_compute_secrets_missing_private_shares<Signer: super::Signer>() {
        let Nk: u32 = 10;
        let Np: u32 = 4;
        let T: u32 = 7;
        let signer_ids: Vec<Vec<u32>> = vec![vec![1, 2, 3], vec![4, 5], vec![6, 7, 8], vec![9, 10]];
        let missing_key_ids = vec![1, 7];
        let mut rng = create_rng();
        let mut signers: Vec<Signer> = signer_ids
            .iter()
            .enumerate()
            .map(|(id, ids)| Signer::new(id.try_into().unwrap(), ids, Nk, Np, T, &mut rng))
            .collect();

        match compute_secrets_missing_private_shares(&mut signers, &mut rng, &missing_key_ids) {
            Ok(polys) => panic!("Got a result with missing public shares: {polys:?}"),
            Err(secret_errors) => {
                for (_, error) in secret_errors {
                    assert!(matches!(error, DkgError::MissingPrivateShares(_)));
                }
            }
        }
    }

    /// Run compute secrets with private shares from a signer that has no public shares.  The
    /// public shares are the group, so such a signer's private shares must not become part of
    /// anyone's secret: the result has to be the same as if they had never arrived.
    pub fn run_compute_secrets_extra_private_shares<Signer: super::Signer>() {
        let num_keys: u32 = 10;
        let num_signers: u32 = 4;
        let threshold: u32 = 7;
        let signer_ids: Vec<Vec<u32>> = vec![vec![1, 2, 3], vec![4, 5], vec![6, 7, 8], vec![9, 10]];
        let mut rng = create_rng();
        let ctx = 0u64.to_be_bytes();
        let mut signers: Vec<Signer> = signer_ids
            .iter()
            .enumerate()
            .map(|(id, ids)| {
                Signer::new(
                    id.try_into().unwrap(),
                    ids,
                    num_signers,
                    num_keys,
                    threshold,
                    &mut rng,
                )
            })
            .collect();

        // Every signer sent private shares, but the last signer is not part of the group
        let mut private_shares = HashMap::new();
        for signer in signers.iter() {
            for (party_id, party_shares) in signer.get_shares() {
                private_shares.insert(party_id, party_shares);
            }
        }
        let outsider = signers.pop().unwrap();
        let public_shares: HashMap<u32, PolyCommitment> = signers
            .iter()
            .flat_map(|s| s.get_poly_commitments(&ctx, &mut rng))
            .map(|comm| (comm.id.id.get_u32(), comm))
            .collect();
        let mut group_private_shares = private_shares.clone();
        for party_id in outsider.get_shares().keys() {
            assert!(!public_shares.contains_key(party_id));
            assert!(group_private_shares.remove(party_id).is_some());
        }

        let mut expected = signers.clone();
        for signer in expected.iter_mut() {
            signer
                .compute_secrets(&group_private_shares, &public_shares, &ctx)
                .expect("the group's own shares must be accepted");
        }
        for signer in signers.iter_mut() {
            signer
                .compute_secrets(&private_shares, &public_shares, &ctx)
                .expect("private shares from outside the group must be ignored, not fail");
        }

        assert_eq!(
            signers, expected,
            "private shares from a signer with no public shares changed the computed secrets"
        );
    }

    /// Check that bad polynomial lengths are properly caught as errors during DKG
    pub fn bad_polynomial_length<Signer: super::Signer, F: Fn(u32) -> u32>(func: F) {
        let num_keys: u32 = 10;
        let num_signers: u32 = 4;
        let threshold: u32 = 7;
        let signer_ids: Vec<Vec<u32>> = vec![vec![1, 2, 3, 4], vec![5, 6, 7], vec![8, 9], vec![10]];
        let mut rng = create_rng();
        let mut signers: Vec<Signer> = signer_ids
            .iter()
            .enumerate()
            .map(|(id, ids)| {
                if *ids == vec![10] {
                    Signer::new(
                        id.try_into().unwrap(),
                        ids,
                        num_signers,
                        num_keys,
                        func(threshold),
                        &mut rng,
                    )
                } else {
                    Signer::new(
                        id.try_into().unwrap(),
                        ids,
                        num_signers,
                        num_keys,
                        threshold,
                        &mut rng,
                    )
                }
            })
            .collect();

        if dkg(&mut signers, &mut rng).is_ok() {
            panic!("DKG should have failed")
        }
    }

    /// Run compute secrets with one party's commitment, and its proof, filed under another party
    pub fn run_compute_secrets_copied_commitment<Signer: super::Signer>() {
        let mut rng = create_rng();
        let ctx = 0u64.to_be_bytes();
        let key_ids: [&[u32]; 3] = [&[1, 2], &[3], &[4, 5]];
        let mut signers: Vec<Signer> = (0u32..)
            .zip(key_ids)
            .map(|(id, ids)| Signer::new(id, ids, 3, 5, 3, &mut rng))
            .collect();
        let private_shares: HashMap<_, _> = signers.iter().flat_map(|s| s.get_shares()).collect();
        let mut public_shares: HashMap<u32, PolyCommitment> = signers
            .iter()
            .flat_map(|s| s.get_poly_commitments(&ctx, &mut rng))
            .map(|comm| (comm.id.id.get_u32(), comm))
            .collect();
        for signer in signers.iter_mut() {
            signer
                .compute_secrets(&private_shares, &public_shares, &ctx)
                .expect("every party's own commitment must be accepted");
        }

        // Party 1 and party 2 exist in v1 and in v2
        public_shares.insert(2, public_shares[&1].clone());
        for signer in signers.iter_mut() {
            let errors = signer
                .compute_secrets(&private_shares, &public_shares, &ctx)
                .expect_err("a copied commitment must be rejected");
            assert!(!errors.is_empty());
            for error in errors.values() {
                assert!(
                    matches!(error, DkgError::BadPublicShares(ids) if *ids == [2]),
                    "{error:?}"
                );
            }
        }
    }

    /// Check that bad polynomial commitments are properly caught as errors during DKG
    pub fn bad_polynomial_commitment<Signer: super::Signer>() {
        let num_keys: u32 = 10;
        let num_signers: u32 = 4;
        let threshold: u32 = 7;
        let signer_ids: Vec<Vec<u32>> = vec![vec![1, 2, 3, 4], vec![5, 6, 7], vec![8, 9], vec![10]];
        let mut rng = create_rng();
        let mut signers: Vec<Signer> = signer_ids
            .iter()
            .enumerate()
            .map(|(id, ids)| {
                Signer::new(
                    id.try_into().unwrap(),
                    ids,
                    num_signers,
                    num_keys,
                    threshold,
                    &mut rng,
                )
            })
            .collect();

        // The code that follows is essentially the same code that we have
        // in the `dkg` helper function above, except we've corrupted the
        // schnorr proof so that we can test verification would fail at
        // the end.
        let ctx = 0u64.to_be_bytes();
        let bad_party_id = 2u32;
        let public_shares: HashMap<u32, PolyCommitment> = signers
            .iter()
            .flat_map(|s| s.get_poly_commitments(&ctx, &mut rng))
            .map(|comm| {
                let party_id = comm.id.id.get_u32();
                if party_id == bad_party_id {
                    // alter the schnorr proof so it will fail verification
                    let mut bad_comm = comm.clone();
                    bad_comm.id.proof.s += Scalar::from(1);
                    (party_id, bad_comm)
                } else {
                    (party_id, comm)
                }
            })
            .collect();
        let mut private_shares = HashMap::new();

        for signer in signers.iter() {
            for (signer_id, signer_shares) in signer.get_shares() {
                private_shares.insert(signer_id, signer_shares);
            }
        }

        let mut secret_errors = HashMap::new();
        for signer in signers.iter_mut() {
            if let Err(signer_secret_errors) =
                signer.compute_secrets(&private_shares, &public_shares, &ctx)
            {
                secret_errors.extend(signer_secret_errors);
            }
        }

        assert!(!secret_errors.is_empty());
    }

    /// Every signing function, and the aggregator, refuse a number of nonces other than one for
    /// each party, instead of leaving some out
    #[allow(non_snake_case)]
    pub fn run_sign_with_wrong_nonce_count<Signer: super::Signer, Aggregator: super::Aggregator>() {
        let mut rng = create_rng();
        let key_ids: Vec<Vec<u32>> = vec![vec![1, 2], vec![3, 4], vec![5, 6]];
        let mut signers: Vec<Signer> = (0u32..)
            .zip(&key_ids)
            .map(|(id, key_ids)| Signer::new(id, key_ids, 3, 6, 5, &mut rng))
            .collect();
        let polys = dkg(&mut signers, &mut rng).unwrap();
        let mut aggregator = Aggregator::new(6, 5);
        aggregator.init(&polys).unwrap();

        let secret_key = Scalar::random(&mut rng);
        let signer_ids = [0, 1, 2];
        let all_key_ids: Vec<u32> = key_ids.concat();
        let mut nonces = Vec::new();
        for (signer, key_ids) in signers.iter_mut().zip(&key_ids) {
            let signer_nonces = signer.gen_nonces(&secret_key, &mut rng);
            let parties = Signer::nonce_party_ids(signer.get_id(), key_ids);
            assert_eq!(signer_nonces.len(), parties.len());
            assert_eq!(
                parties,
                Aggregator::nonce_party_ids(signer.get_id(), key_ids)
            );
            nonces.extend(signer_nonces);
        }
        let parties = nonces.len();
        let msg = b"msg";
        let shares: Vec<_> = signers
            .iter()
            .flat_map(|s| s.sign(msg, &signer_ids, &all_key_ids, &nonces).unwrap())
            .collect();
        aggregator
            .sign(msg, &nonces, &shares, &all_key_ids)
            .unwrap();

        let mut longer = nonces.clone();
        longer.push(nonces[0].clone());
        for bad in [&nonces[1..], &longer[..], &[]] {
            let expected = NonceError::BadCount(parties, bad.len());
            for signer in &signers {
                let results = [
                    signer.sign(msg, &signer_ids, &all_key_ids, bad),
                    signer.sign_schnorr(msg, &signer_ids, &all_key_ids, bad),
                    signer.sign_taproot(msg, &signer_ids, &all_key_ids, bad, None),
                ];
                for result in results {
                    assert_eq!(result.unwrap_err(), SigningError::Nonce(expected.clone()));
                }
                let result = signer.compute_intermediate(msg, &signer_ids, &all_key_ids, bad);
                assert_eq!(result.unwrap_err(), expected);
            }
            let expected = AggregatorError::BadNonceLen(parties, bad.len());
            let result = aggregator.sign(msg, bad, &shares, &all_key_ids);
            assert_eq!(result.unwrap_err(), expected);
            let result = aggregator.sign_schnorr(msg, bad, &shares, &all_key_ids);
            assert_eq!(result.unwrap_err(), expected);
            let result = aggregator.sign_taproot(msg, bad, &shares, &all_key_ids, None);
            assert_eq!(result.unwrap_err(), expected);
        }
    }
}

#[cfg(test)]
mod test {
    use hashbrown::HashMap;
    use polynomial::Polynomial;

    use super::{test_helpers::dkg, Aggregator as AggregatorTrait, Signer as SignerTrait};
    #[cfg(feature = "with_v1")]
    use crate::v1;
    use crate::{
        common::PublicNonce,
        curve::scalar::Scalar,
        errors::{AggregatorError, LoadError, SigningError},
        util::create_rng,
        v2,
    };

    const KEY_IDS: [&[u32]; 3] = [&[1, 2], &[3], &[4, 5]];

    fn new_signers<Signer: SignerTrait>() -> Vec<Signer> {
        let mut rng = create_rng();
        (0u32..)
            .zip(KEY_IDS)
            .map(|(id, key_ids)| Signer::new(id, key_ids, 3, 5, 3, &mut rng))
            .collect()
    }

    /// States that a signer can have saved are loaded, others are an error and not a panic
    fn load<Signer: SignerTrait>() {
        let mut signers = new_signers::<Signer>();
        let before_dkg = signers[0].save();
        assert!(Signer::load(&before_dkg).unwrap() == signers[0]);

        dkg(&mut signers, &mut create_rng()).unwrap();
        let state = signers[0].save();
        assert!(Signer::load(&state).unwrap() == signers[0]);

        let error = |change: fn(&mut super::SignerState)| {
            let mut state = state.clone();
            change(&mut state);
            Signer::load(&state).unwrap_err()
        };
        assert_eq!(error(|s| s.threshold = 0), LoadError::ZeroThreshold);
        for change in [
            |s: &mut super::SignerState| {
                s.parties[0].1.private_keys.pop();
                // v2 has two keys here, so one is left
            },
            |s: &mut super::SignerState| s.parties[0].1.private_keys[0].0 = 9,
        ] {
            assert!(matches!(error(change), LoadError::PrivateKeys(_)));
        }
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn load_v1() {
        load::<v1::Signer>();

        let mut state = new_signers::<v1::Signer>()[0].save();
        let extra = state.parties[1].1.private_keys[0];
        state.parties[0].1.private_keys.push(extra);
        assert_eq!(
            <v1::Signer as SignerTrait>::load(&state).unwrap_err(),
            LoadError::PrivateKeys(1)
        );
    }

    #[test]
    fn load_v2() {
        load::<v2::Signer>();

        let mut state = new_signers::<v2::Signer>()[0].save();
        state.parties.push(state.parties[0].clone());
        assert_eq!(
            <v2::Signer as SignerTrait>::load(&state).unwrap_err(),
            LoadError::PartyCount(2)
        );
        state.parties.clear();
        assert_eq!(
            <v2::Signer as SignerTrait>::load(&state).unwrap_err(),
            LoadError::PartyCount(0)
        );
    }

    /// A v2 signer has a private key for each key ID only after a DKG round
    #[test]
    fn signing_without_a_key_v2() {
        let signer = &mut new_signers::<v2::Signer>()[0];
        let mut rng = create_rng();
        let nonces: Vec<PublicNonce> = signer.gen_nonces(&Scalar::random(&mut rng), &mut rng);
        for result in [
            SignerTrait::sign(signer, b"msg", &[0], &[1, 2], &nonces),
            signer.sign_schnorr(b"msg", &[0], &[1, 2], &nonces),
            signer.sign_taproot(b"msg", &[0], &[1, 2], &nonces, None),
        ] {
            assert_eq!(result.unwrap_err(), SigningError::MissingPrivateKey(1));
        }
    }

    /// A state with an empty polynomial still loads, because its key can sign, but has no
    /// commitment to give
    fn empty_polynomial<Signer: SignerTrait>() {
        let mut state = new_signers::<Signer>()[1].save();
        state.parties[0].1.polynomial = Some(Polynomial::new(vec![]));
        let signer = Signer::load(&state).unwrap();
        assert!(signer
            .get_poly_commitments(&[], &mut create_rng())
            .is_empty());
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn empty_polynomial_v1() {
        empty_polynomial::<v1::Signer>();
    }

    #[test]
    fn empty_polynomial_v2() {
        empty_polynomial::<v2::Signer>();
    }

    /// An aggregator without a key returns an error, and `init` refuses commitments of the wrong
    /// length
    fn aggregator_without_a_key<Aggregator: AggregatorTrait, Signer: SignerTrait>() {
        let mut aggregator = Aggregator::new(5, 3);
        for result in [
            aggregator.sign(b"msg", &[], &[], &[]).map(|_| ()),
            aggregator.sign_schnorr(b"msg", &[], &[], &[]).map(|_| ()),
            aggregator
                .sign_taproot(b"msg", &[], &[], &[], None)
                .map(|_| ()),
        ] {
            assert_eq!(result, Err(AggregatorError::MissingGroupKey));
        }

        let mut rng = create_rng();
        let comms: HashMap<u32, _> = new_signers::<Signer>()
            .iter()
            .flat_map(|s| s.get_poly_commitments(&[], &mut rng))
            .map(|comm| (comm.id.id.get_u32(), comm))
            .collect();
        for longer in [false, true] {
            let mut comms = comms.clone();
            let comm = comms.get_mut(&1).unwrap();
            if longer {
                comm.poly.push(comm.poly[0]);
            } else {
                comm.poly.pop();
            }
            assert_eq!(
                aggregator.init(&comms),
                Err(AggregatorError::BadPolyCommitments(vec![Scalar::from(1)]))
            );
        }
        aggregator.init(&comms).unwrap();
    }

    #[test]
    #[cfg(feature = "with_v1")]
    fn aggregator_without_a_key_v1() {
        aggregator_without_a_key::<v1::Aggregator, v1::Signer>();
        assert_eq!(
            v1::Aggregator::new(5, 3).check_signature_shares(b"msg", &[], &[], None),
            AggregatorError::MissingGroupKey
        );
    }

    #[test]
    fn aggregator_without_a_key_v2() {
        aggregator_without_a_key::<v2::Aggregator, v2::Signer>();
        assert_eq!(
            v2::Aggregator::new(5, 3).check_signature_shares(b"msg", &[], &[], &[], None),
            AggregatorError::MissingGroupKey
        );
    }
}
