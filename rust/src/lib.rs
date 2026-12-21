//! `open-engine`: the reference implementation of the algorithm specified in `lean/OpenEngine`.
//!
//! - [`quantile`], [`aggregate::quantile_counted`] and [`aggregate::median`]: the weighted lower
//!   quantile and median (`OpenEngine.quantile`, `OpenEngine.med`);
//! - [`aggregate::base`]: the weighted sum of criterion medians;
//! - [`priority`]: priority with clipped community-interest, feature and aging terms;
//! - [`rank`]: the number of sessions ahead in the ranking;
//! - [`gate`]: the capped class-quorum gate.
//!
//! The crate is translated to Lean by Charon and Aeneas (`refinement/`), and each function is
//! proved equal to its specification there. It stays inside the subset Aeneas handles: `no_std`,
//! no `unsafe`, no floats, `while` loops over indices instead of iterators and closures, and
//! products taken in a wider type so they never overflow. Sums stay in range under the bounds
//! each refinement theorem states.

#![no_std]
#![forbid(unsafe_code)]

pub mod aggregate;
pub mod arith;
pub mod gate;
pub mod priority;
pub mod rank;

/// One reviewer's ballot on one criterion (`OpenEngine.Ballot`): reviewer key, aggregation
/// weight, fixed-point score.
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub struct Ballot {
    pub key: u64,
    pub w: u64,
    pub s: i64,
}

/// Total weight `W`.
pub fn total_weight(bs: &[Ballot]) -> u64 {
    let mut acc: u64 = 0;
    let mut i: usize = 0;
    while i < bs.len() {
        acc += bs[i].w;
        i += 1;
    }
    acc
}

/// Weight of the ballots scoring at most `t` (`wLe t`).
pub fn weight_le(bs: &[Ballot], t: i64) -> u64 {
    let mut acc: u64 = 0;
    let mut i: usize = 0;
    while i < bs.len() {
        if bs[i].s <= t {
            acc += bs[i].w;
        }
        i += 1;
    }
    acc
}

/// Weighted lower quantile at `num/den`: the smallest ballot score `c` with
/// `num · W ≤ den · wLe c` (`OpenEngine.quantile`). `None` for an empty list.
pub fn quantile(num: u64, den: u64, bs: &[Ballot]) -> Option<i64> {
    let total = total_weight(bs);
    let mut best: Option<i64> = None;
    let mut i: usize = 0;
    while i < bs.len() {
        let c = bs[i].s;
        let mass = weight_le(bs, c);
        if (num as u128) * (total as u128) <= (den as u128) * (mass as u128) {
            best = match best {
                None => Some(c),
                Some(b) => {
                    if c < b {
                        Some(c)
                    } else {
                        Some(b)
                    }
                }
            };
        }
        i += 1;
    }
    best
}

#[cfg(test)]
mod tests {
    use super::*;

    fn b(key: u64, w: u64, s: i64) -> Ballot {
        Ballot { key, w, s }
    }

    #[test]
    fn small_cases() {
        assert_eq!(
            quantile(1, 2, &[b(0, 1, 10), b(1, 1, 30), b(2, 1, 20)]),
            Some(20)
        );
        assert_eq!(
            quantile(1, 2, &[b(0, 3, 10), b(1, 1, 30), b(2, 1, 20)]),
            Some(10)
        );
        assert_eq!(quantile(1, 2, &[b(0, 1, 10), b(1, 1, 30)]), Some(10));
        assert_eq!(
            quantile(1, 4, &[b(0, 1, 10), b(1, 1, 20), b(2, 1, 30), b(3, 1, 40)]),
            Some(10)
        );
        assert_eq!(
            quantile(3, 4, &[b(0, 1, 10), b(1, 1, 20), b(2, 1, 30), b(3, 1, 40)]),
            Some(30)
        );
        assert_eq!(quantile(1, 2, &[]), None);
    }

    #[test]
    fn negative_scores() {
        assert_eq!(
            quantile(1, 2, &[b(0, 1, -5), b(1, 1, -7), b(2, 1, 3)]),
            Some(-5)
        );
    }

    #[test]
    fn order_does_not_matter() {
        let a = [b(0, 2, 7), b(1, 1, -3), b(2, 5, 12), b(3, 1, 0)];
        let r = [a[3], a[1], a[0], a[2]];
        for (n, d) in [(1, 2), (1, 4), (3, 4), (1, 1), (0, 1)] {
            assert_eq!(quantile(n, d, &a), quantile(n, d, &r));
        }
    }
}
