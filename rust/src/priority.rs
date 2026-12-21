//! Priority (`OpenEngine.priority`):
//!
//! ```text
//! P(s) = Base(s) + CI(s) + Σ_k clip(⌊β_k · feature_k(s) / S⌋, −B_k, +B_k) + min(γ · age(s), A_max)
//! CI(s) = sign(n) · min(B_ci, κ_ci · Nat.log2(1 + |n|)),  n = ups − downs
//! ```
//!
//! `⌊x / S⌋` is Lean's Euclidean `/` on `Int` (the floor, `div_floor`), not Rust's truncating
//! `/`. Products are in `i128`/`u128`; the refinement proofs assume `PrioBounds`.

use crate::arith::{div_floor, log2};

/// The priority parameters (`OpenEngine.PrioParams`).
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub struct PrioParams {
    pub s: u64,
    pub bci: u64,
    pub kappa_ci: u64,
    pub gamma: u64,
    pub a_max: u64,
}

/// One side feature (`OpenEngine.Feature`): its coefficient `β` (on scale S), its clip `B` and
/// its value.
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub struct Feature {
    pub beta: i64,
    pub b: u64,
    pub value: i64,
}

/// `clip B x = clip(x, −B, +B)`. Needs `B ≤ 2^62` for the result to fit `i64`.
pub fn clip(b: u64, x: i128) -> i64 {
    let bb = b as i128;
    let y = if x < -bb {
        -bb
    } else if bb < x {
        bb
    } else {
        x
    };
    y as i64
}

/// `ciMag Bci κ n = min(B_ci, κ_ci · log2(1 + |n|))`. `|n| ≤ 2^63`, so `1 + |n|` fits `u64`.
pub fn ci_mag(bci: u64, kappa: u64, n: i64) -> u64 {
    let a = n.unsigned_abs();
    let l = log2(a + 1);
    let p = (kappa as u128) * (l as u128);
    if p <= bci as u128 {
        p as u64
    } else {
        bci
    }
}

/// `CI Bci κ n = sign(n) · ciMag`. Needs `B_ci ≤ 2^62`.
pub fn ci(bci: u64, kappa: u64, n: i64) -> i64 {
    let m = ci_mag(bci, kappa, n) as i64;
    if 0 <= n {
        m
    } else {
        -m
    }
}

/// `Feature.term S f = clip(⌊β · value / S⌋, −B, +B)`.
pub fn feature_term(s: u64, f: &Feature) -> i64 {
    clip(
        f.b,
        div_floor((f.beta as i128) * (f.value as i128), s as i128),
    )
}

/// `featSum S fs`: the sum of the clipped feature terms. Needs `Σ B_k ≤ 2^62`.
pub fn feat_sum(s: u64, fs: &[Feature]) -> i64 {
    let mut acc: i64 = 0;
    let mut i: usize = 0;
    while i < fs.len() {
        acc += feature_term(s, &fs[i]);
        i += 1;
    }
    acc
}

/// `aging pp age = min(γ · age, A_max)` (the product in `u128`).
pub fn aging(gamma: u64, a_max: u64, age: u64) -> u64 {
    let p = (gamma as u128) * (age as u128);
    if p <= a_max as u128 {
        p as u64
    } else {
        a_max
    }
}

/// `priority pp base votes feats age = base + CI + featSum + aging`. Needs `PrioBounds`:
/// `|base| ≤ 2^62` and `B_ci + Σ B_k + A_max < 2^62`.
pub fn priority(pp: &PrioParams, base: i64, votes: i64, fs: &[Feature], age: u64) -> i64 {
    let c = ci(pp.bci, pp.kappa_ci, votes);
    let f = feat_sum(pp.s, fs);
    let a = aging(pp.gamma, pp.a_max, age) as i64;
    base + c + f + a
}

#[cfg(test)]
mod tests {
    use super::*;

    // Arbitrary parameters for the tests.
    const PP: PrioParams = PrioParams {
        s: 100,
        bci: 12,
        kappa_ci: 2,
        gamma: 1,
        a_max: 9,
    };

    #[test]
    fn ci_values() {
        assert_eq!(ci(12, 2, 0), 0);
        assert_eq!(ci(12, 2, 1), 2);
        assert_eq!(ci(12, 2, -1), -2);
        assert_eq!(ci(12, 2, 62), 10); // log2(63) = 5
        assert_eq!(ci(12, 2, 63), 12); // log2(64) = 6: the clip is reached
        assert_eq!(ci(12, 2, -100_000), -12);
        assert_eq!(ci(12, 2, i64::MIN), -12);
        assert_eq!(ci(12, 2, i64::MAX), 12);
    }

    #[test]
    fn feature_rounding_is_floor() {
        // ⌊−7·1 / 2⌋ = −4 (Lean's Euclidean `/`), not −3
        assert_eq!(
            feature_term(
                2,
                &Feature {
                    beta: -7,
                    b: 100,
                    value: 1
                }
            ),
            -4
        );
        assert_eq!(
            feature_term(
                2,
                &Feature {
                    beta: 7,
                    b: 100,
                    value: 1
                }
            ),
            3
        );
        assert_eq!(
            feature_term(
                1,
                &Feature {
                    beta: 1000,
                    b: 50,
                    value: 1
                }
            ),
            50
        );
        assert_eq!(
            feature_term(
                1,
                &Feature {
                    beta: -1000,
                    b: 50,
                    value: 1
                }
            ),
            -50
        );
        assert_eq!(
            feature_term(
                0,
                &Feature {
                    beta: 5,
                    b: 50,
                    value: 5
                }
            ),
            0
        );
        assert_eq!(
            feature_term(
                1,
                &Feature {
                    beta: i64::MIN,
                    b: 50,
                    value: i64::MIN
                }
            ),
            50
        );
    }

    #[test]
    fn priority_sums_terms() {
        let fs = [
            Feature {
                beta: 0,
                b: 4,
                value: 99,
            },
            Feature {
                beta: 100,
                b: 4,
                value: 3,
            },
        ];
        // base 50, CI(3) = 2·log2(4) = 4, features 0 + 3, aging min(1·5, 9) = 5
        assert_eq!(priority(&PP, 50, 3, &fs, 5), 50 + 4 + 3 + 5);
        assert_eq!(priority(&PP, -50, -3, &[], 1000), -50 - 4 + 9);
        assert_eq!(aging(1, 9, u64::MAX), 9);
    }
}
