//! Aggregation over one criterion's ballots.
//!
//! - the score `M_c = med(counted B_c)`, the weighted lower median of the ballots with nonzero
//!   weight;
//! - the gate floor `G_c = Q_ρ(counted B_c)`, a lower quantile;
//! - `Base = ⌊Σ_c α_c · M_c / S⌋` over the criteria (`OpenEngine.base`).

use crate::arith::div_floor;
use crate::{total_weight, weight_le, Ballot};

/// `OpenEngine.quantile num den (counted bs)`: the smallest score `c` of a ballot with nonzero
/// weight with `num · W ≤ den · wLe c`. Zero weights add nothing to `W` or `wLe`, so the sums run
/// over every ballot; only the candidates are filtered. `None` when no ballot has weight.
pub fn quantile_counted(num: u64, den: u64, bs: &[Ballot]) -> Option<i64> {
    let total = total_weight(bs);
    let mut best: Option<i64> = None;
    let mut i: usize = 0;
    while i < bs.len() {
        let b = bs[i];
        if b.w != 0 {
            let mass = weight_le(bs, b.s);
            if (num as u128) * (total as u128) <= (den as u128) * (mass as u128) {
                best = match best {
                    None => Some(b.s),
                    Some(x) => {
                        if b.s < x {
                            Some(b.s)
                        } else {
                            Some(x)
                        }
                    }
                };
            }
        }
        i += 1;
    }
    best
}

/// `OpenEngine.med (counted bs)`, the weighted lower median.
pub fn median(bs: &[Ballot]) -> Option<i64> {
    quantile_counted(1, 2, bs)
}

/// One criterion's weight and score for `Base`: `(α_c, M_c)`.
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub struct Crit {
    pub alpha: u64,
    pub m: i64,
}

/// `OpenEngine.baseSum`: `Σ_c α_c · M_c`, in `i128`.
pub fn base_sum(cs: &[Crit]) -> i128 {
    let mut acc: i128 = 0;
    let mut i: usize = 0;
    while i < cs.len() {
        let c = cs[i];
        acc += (c.alpha as i128) * (c.m as i128);
        i += 1;
    }
    acc
}

/// `OpenEngine.base S crit = ⌊Σ_c α_c · M_c / S⌋` (0 at `S = 0`). Needs `Σ α ≤ S`,
/// `Σ α ≤ 2^62` and `|M_c| ≤ 2^62` for the result to fit `i64`.
pub fn base(s: u64, cs: &[Crit]) -> i64 {
    div_floor(base_sum(cs), s as i128) as i64
}

#[cfg(test)]
mod tests {
    use super::*;

    fn b(key: u64, w: u64, s: i64) -> Ballot {
        Ballot { key, w, s }
    }

    #[test]
    fn zero_weights_are_not_candidates() {
        // a zero-weight ballot's score is never the result
        assert_eq!(median(&[b(0, 0, -50), b(1, 1, 10), b(2, 1, 20)]), Some(10));
        assert_eq!(median(&[b(0, 0, 5)]), None);
        assert_eq!(
            quantile_counted(1, 4, &[b(0, 2, 30), b(1, 0, 1), b(2, 2, 40)]),
            Some(30)
        );
    }

    #[test]
    fn base_is_floor_of_weighted_sum() {
        // arbitrary weights and scores
        let cs = [Crit { alpha: 6, m: 7 }, Crit { alpha: 4, m: -3 }];
        assert_eq!(base_sum(&cs), 6 * 7 - 4 * 3);
        assert_eq!(base(10, &cs), 3); // ⌊30 / 10⌋
        assert_eq!(
            base(10, &[Crit { alpha: 10, m: -1 }, Crit { alpha: 0, m: 9 }]),
            -1
        );
        assert_eq!(base(0, &cs), 0);
    }
}
