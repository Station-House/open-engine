//! The gate (`OpenEngine.gate`):
//!
//! ```text
//! no tier: Gate(s) = Valid(s)
//! tier t:  Gate(s) = Valid(s) ∧ n_panel > 0
//!                  ∧ G_impact(s) ≥ τ                              -- Q_ρ floor over the panel
//!                  ∧ Σ_K min(seats_K, c·n_panel·S) ≥ q·n_panel·S  -- capped class quorum
//!                  ∧ seats_human ≥ h·n_panel·S                    -- human-support term
//! seats_K = ⌊supporters_K · n_eff_K / k_K⌋                        -- on scale S
//! ```
//!
//! Every fraction is cross-multiplied, as in the specification, so nothing divides by a
//! parameter. Seat counts and sums are `u128`; the refinement proof assumes `GateBounds` (tier
//! fractions, `n` and `S` at most `2^16`, each class's supporters and effective size at most
//! `2^32`, at most `2^16` classes), under which no product or sum overflows.

use crate::aggregate::quantile_counted;
use crate::Ballot;

/// One gate tier (`OpenEngine.Tier`): quorum `q = qn/qd`, per-class cap `c = cn/cd`,
/// human-support term `h = hn/hd`, impact floor `τ` and its quantile `ρ = ρn/ρd`.
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub struct Tier {
    pub qn: u64,
    pub qd: u64,
    pub cn: u64,
    pub cd: u64,
    pub hn: u64,
    pub hd: u64,
    pub tau: i64,
    pub rho_n: u64,
    pub rho_d: u64,
}

/// One class's tally on a session's panel (`OpenEngine.ClassTally`).
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub struct ClassTally {
    /// seated panelists in the class, abstainers included
    pub k: u64,
    /// the class's effective size on scale S
    pub neff: u64,
    /// seated panelists who support the session
    pub sup: u64,
    /// a human class
    pub human: bool,
}

/// `seats_K = ⌊sup · n_eff / k⌋` (0 when `k = 0`).
pub fn seats(c: &ClassTally) -> u128 {
    if c.k == 0 {
        0
    } else {
        (c.sup as u128) * (c.neff as u128) / (c.k as u128)
    }
}

/// `min(x, c)`, as Lean writes it.
pub fn cap_at128(c: u128, x: u128) -> u128 {
    if x <= c {
        x
    } else {
        c
    }
}

/// The per-class cap `c·n·S`, cross-multiplied: `qd·cn·n·S`.
pub fn class_cap(t: &Tier, s: u64, n: u64) -> u128 {
    (t.qd as u128) * (t.cn as u128) * (n as u128) * (s as u128)
}

/// The quorum target `q·n·S`, cross-multiplied: `cd·qn·n·S`.
pub fn quorum_req(t: &Tier, s: u64, n: u64) -> u128 {
    (t.cd as u128) * (t.qn as u128) * (n as u128) * (s as u128)
}

/// A class's capped contribution `min(cd·qd·seats_K, qd·cn·n·S)`.
pub fn cap_seat(t: &Tier, s: u64, n: u64, c: &ClassTally) -> u128 {
    cap_at128(
        class_cap(t, s, n),
        (t.cd as u128) * (t.qd as u128) * seats(c),
    )
}

/// `Σ_K capSeat`.
pub fn quorum_sum(t: &Tier, s: u64, n: u64, cs: &[ClassTally]) -> u128 {
    let mut acc: u128 = 0;
    let mut i: usize = 0;
    while i < cs.len() {
        acc += cap_seat(t, s, n, &cs[i]);
        i += 1;
    }
    acc
}

/// Seat support from human classes (uncapped).
pub fn human_seats(cs: &[ClassTally]) -> u128 {
    let mut acc: u128 = 0;
    let mut i: usize = 0;
    while i < cs.len() {
        let c = cs[i];
        if c.human {
            acc += seats(&c);
        }
        i += 1;
    }
    acc
}

/// The impact floor `Q_ρ` over the counted impact ballots clears `τ`; a missing floor fails.
pub fn impact_met(t: &Tier, impact: &[Ballot]) -> bool {
    match quantile_counted(t.rho_n, t.rho_d, impact) {
        None => false,
        Some(g) => t.tau <= g,
    }
}

/// The capped class quorum is met.
pub fn quorum_met(t: &Tier, s: u64, n: u64, cs: &[ClassTally]) -> bool {
    quorum_req(t, s, n) <= quorum_sum(t, s, n, cs)
}

/// The human-support term is met: `hn·n·S ≤ hd·seats_human`.
pub fn human_met(t: &Tier, s: u64, n: u64, cs: &[ClassTally]) -> bool {
    (t.hn as u128) * (n as u128) * (s as u128) <= (t.hd as u128) * human_seats(cs)
}

/// The gate. `tier = None` checks validity only. `n` is the seat count with abstainers
/// included, so low turnout fails safe.
pub fn gate(
    tier: Option<Tier>,
    s: u64,
    valid: bool,
    n: u64,
    impact: &[Ballot],
    cs: &[ClassTally],
) -> bool {
    match tier {
        None => valid,
        Some(t) => {
            valid
                && 0 < n
                && impact_met(&t, impact)
                && quorum_met(&t, s, n, cs)
                && human_met(&t, s, n, cs)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // `OpenEngine.exampleTier`: q = 1/2, c = 1/4, h = 1/8, τ = 60, ρ = 1/4.
    const T: Tier = Tier {
        qn: 1,
        qd: 2,
        cn: 1,
        cd: 4,
        hn: 1,
        hd: 8,
        tau: 60,
        rho_n: 1,
        rho_d: 4,
    };
    const S: u64 = 100;

    /// A class of `k` seated members, `sup` of them supporting, with effective size `k·S`.
    fn class(k: u64, sup: u64, human: bool) -> ClassTally {
        ClassTally {
            k,
            neff: k * S,
            sup,
            human,
        }
    }

    fn ballots(scores: &[i64]) -> [Ballot; 8] {
        let mut out = [Ballot { key: 0, w: 0, s: 0 }; 8];
        let mut i = 0;
        while i < scores.len() {
            out[i] = Ballot {
                key: i as u64,
                w: 1,
                s: scores[i],
            };
            i += 1;
        }
        out
    }

    #[test]
    fn no_tier_is_validity() {
        assert!(gate(None, S, true, 0, &[], &[]));
        assert!(!gate(None, S, false, 8, &[], &[]));
    }

    #[test]
    fn passes_with_broad_support() {
        let impact = ballots(&[70, 80, 65, 90, 75, 61, 88, 72]);
        // support spread over three classes of mixed sizes and kinds
        let cs = [
            class(2, 2, true),
            class(1, 1, true),
            class(2, 1, false),
            class(2, 0, true),
            class(1, 0, false),
        ];
        assert!(quorum_met(&T, S, 8, &cs));
        assert!(human_met(&T, S, 8, &cs));
        assert!(gate(Some(T), S, true, 8, &impact, &cs));
    }

    #[test]
    fn one_class_cannot_meet_the_quorum() {
        let impact = ballots(&[70, 80, 65, 90, 75, 61, 88, 72]);
        // one class holding every seat, all supporting, is capped at c·n < q·n, whatever its kind
        for human in [true, false] {
            let cs = [class(8, 8, human)];
            assert!(!quorum_met(&T, S, 8, &cs));
            assert!(!gate(Some(T), S, true, 8, &impact, &cs));
        }
    }

    #[test]
    fn low_impact_floor_fails() {
        let impact = ballots(&[10, 20, 65, 90, 75, 61, 88, 15]);
        let cs = [class(4, 4, true), class(2, 2, false), class(2, 2, true)];
        assert!(quorum_met(&T, S, 8, &cs));
        assert!(!impact_met(&T, &impact));
        assert!(!gate(Some(T), S, true, 8, &impact, &cs));
    }

    #[test]
    fn empty_panel_fails() {
        assert!(!gate(Some(T), S, true, 0, &[], &[]));
    }

    #[test]
    fn seats_floor_and_zero_k() {
        assert_eq!(
            seats(&ClassTally {
                k: 3,
                neff: 200,
                sup: 2,
                human: false
            }),
            133
        );
        assert_eq!(
            seats(&ClassTally {
                k: 0,
                neff: 200,
                sup: 2,
                human: false
            }),
            0
        );
    }
}
