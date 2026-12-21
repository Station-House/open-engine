# Design: a robust consensus algorithm with proofs

This note explains what the algorithm in this repository does, what it guarantees, and where
those guarantees stop. Every claim below is a Lean theorem in `lean/OpenEngine/`; theorem names
are given in `code font`.

## The setting

A **session** is something a community wants judged: a proposal, an experiment, a submission. A
**panel** of reviewers scores it on one or more **criteria**. The algorithm turns those scores
into three things:

1. a **score per criterion**: a robust middle value of the panel's ballots;
2. a **priority**, which orders sessions against each other;
3. a **gate**: a yes/no decision on whether the session clears a bar at all.

A **ballot** is one reviewer's score on one criterion, with a weight
(`OpenEngine.Ballot`: a pseudonymous key, a natural-number weight, an integer score on a
fixed-point scale `S`). How weights are assigned is outside this repository: the theorems hold
for any weights.

## The adversary model

The theorems split every list of ballots into **honest** and **adversarial** parts by an
arbitrary predicate on reviewer keys (`H honest l`, `A honest l`). Nothing is assumed about the
adversarial ballots: they can take any score, any weight, and they can be chosen after seeing
the honest ones. The guarantees are stated in terms of the adversary's **share**: the fraction
`f` of the total weight it holds.

The guarantees hold when the adversary knows the algorithm and every parameter. Nothing here
depends on secrecy.

## Stage 1: the weighted median and quantiles

The score on a criterion is the **weighted lower median** of the ballots with nonzero weight:
the smallest score `c` such that at least half the weight is at or below `c`. More generally,
`quantile num den l` is the smallest score with at least a `num/den` fraction of the weight at
or below it (`OpenEngine.quantile`, `OpenEngine.med`).

Guarantees:

- **Honest bounds** (`med_box`, `med_le_honest_quantile`, `honest_quantile_le_med`): while the
  adversary holds less than half the weight, the median lies between two quantiles of the
  **honest** ballots alone. The adversary can move the median within the honest spread, but not
  outside it. The band narrows as `f` falls.
- **Quantile bounds** (`quantile_le_honest_quantile`, `honest_quantile_le_quantile`): the same
  holds for any lower quantile `ρ`, while `f < ρ`.
- **Monotonicity** (`med_mono_raise`, `quantile_mono_raise`): raising one ballot's score never
  lowers the median or any quantile.
- **Order independence** (`med_perm`, `quantile_perm`): the result does not depend on the order
  in which ballots arrive.

## Stage 2: priority and rank

Sessions are ordered by a priority (`OpenEngine.priority`):

```
P(s) = Base(s) + CI(s) + Σ_k clip(β_k · feature_k(s) / S, ±B_k) + min(γ · age(s), A_max)
Base(s) = ⌊Σ_c α_c · M_c(s) / S⌋          (M_c = the median on criterion c)
CI(s)   = sign(n) · min(B_ci, κ · log2(1 + |n|)),   n = up-votes − down-votes
```

`Base` is the weighted sum of the criterion medians. The other three terms are **side signals**,
and each is **clipped**: community interest (`CI`) grows only logarithmically in net votes and
is capped at `B_ci`; each optional feature is capped at `B_k`; age is capped at `A_max`.

Guarantees:

- **Clipped signals** (`priority_ci_bound`, `priority_feature_bound`): whatever the votes or a
  feature's value, that signal moves `P` by at most twice its clip. A vote brigade, of any size,
  buys at most `2·B_ci`.
- **Monotonicity** (`aggMed_mono_raise`, `base_mono_raise`, `ahead_mono`): raising an honest
  score never lowers `Base`, never lowers `P`, and never moves the session back in the ranking.
  Between two evaluations, where votes and features may change, `P` falls by at most the clipped
  signals' total (`priority_loss_bound`).
- **Rank margin** (`rank_margin`, `priority_margin`, `rank_margin_ballots`): compare the actual
  ranking with the **honest** one, computed from the honest ballots, votes and features alone.
  A session's position moves by at most the number of other sessions whose honest priority lies
  within a computable margin `Δ` of its own. Here `Δ` is the honest band's width plus the clips,
  so a session far from its neighbours cannot be displaced at all.

## Stage 3: the gate

The gate (`OpenEngine.gate`) passes a session only if all of these hold:

- **Validity:** the session is valid. This is an input: whatever a deployment requires.
- **A non-empty panel.**
- **An impact floor:** a low quantile `Q_ρ` of one criterion's ballots is at least `τ`. Most of
  the panel, not just its median, must rate the session above the floor.
- **A capped class quorum:** reviewers fall into **classes**. Each class contributes support
  seats, but no class contributes more than `c·n` (a fraction `c` of the `n` seats). The capped
  total must reach `q·n`.
- **A human-support term:** the support from classes marked human must reach `h·n`.

A **tier** sets `q`, `c`, `h`, `τ` and `ρ` (`OpenEngine.Tier`). The theorems hold for every
well-formed tier (`Tier.WF`: `c < q` and `h ≤ q`). The one concrete tier in the repository,
`exampleTier`, is illustrative only.

Guarantees:

- **No single class** (`capSeat_lt_quorum`, `quorum_fails_single_class`, `quorum_two_classes`):
  because `c < q`, one class alone can never meet the quorum, however many seats it holds. A
  passing gate always has support from at least two classes.
- **Monotone in support** (`gate_mono_support`, `gate_mono_raise`): more support, or a higher
  impact score, never turns a pass into a fail.
- **Honest support** (`gate_honest_support`, `gate_honest_support_count`,
  `gate_some_honest_support`): if the gate passes and the adversary holds at most a fraction `f`
  of the seats, the honest capped support alone is within `f·n` of the quorum. While `f < q`,
  a passing gate always has some honest support.
- **Gate margin** (`gate_margin`, `gate_margin_dist`, `gate_margin_half`,
  `human_clause_subsumed`): the gate's outcome differs from the honest gate's only if the honest
  result was already close. Either `τ` lies inside the honest band of the impact floor, or the
  honest quorum, or honest human support, was within the adversary's reach. With at most `N`
  non-human classes and `h ≤ q − N·c`, the human term never flips the gate on its own.

## Panel tails: how likely is a bad panel?

The guarantees above are conditional on the adversary's share of the **panel**. If panels are
drawn at random from a larger pool, the share on the panel is itself random. `Tails.lean` bounds
the probability that a uniformly drawn panel of `m` seats holds at least `t` adversaries, for
any pool:

- `tail_union`: the union bound `C(m,t)·(pa/pd)^t` when the pool's adversarial share is at most
  `pa/pd`;
- `tail_inclusion`: exact sampling (without replacement) is bounded by the binomial;
- `binTail_share`: a larger share never gives a smaller tail;
- `tail_sublist`, `tail_history`: if the seated panel is any subset of a larger set of
  distinct draws, chosen however the adversary likes, its tail is bounded by the tail of every
  identity drawn.

Probabilities are stated as cross-multiplied counts of equally likely outcomes, so the proofs
use no real numbers.

## How the code relates to the specification

`rust/` is a reference implementation in a subset of Rust that
[Charon](https://github.com/AeneasVerif/charon) and [Aeneas](https://github.com/AeneasVerif/aeneas)
translate to Lean (`refinement/Refinement/Extracted/`, generated, never edited by hand). The
refinement theorems in `refinement/Refinement/` prove that each Rust function returns exactly the
specification's value:

| Rust | Specification | Theorem | Assumes |
|---|---|---|---|
| `quantile` | `quantile` | `quantile_refines` | total weight fits `u64` |
| `aggregate::quantile_counted`, `median` | `quantile`/`med` of the counted ballots | `quantile_counted_refines`, `median_refines` | total weight fits `u64` |
| `aggregate::base` | `base` | `base_refines` | `AggBounds` |
| `priority::priority` | `priority` | `priority_refines` | `PrioBounds` |
| `gate::gate` | `gate` | `gate_refines` | `GateBounds` |
| `rank::ahead` | `ahead` | `ahead_refines` | the number of keys fits `u64` |
| `arith::div_floor`, `log2`, `cap_at` | Lean's `/`, `Nat.log2`, `capAt` | `div_floor_spec`, `log2_spec`, `cap_at_spec` | `0 ≤ d` for `div_floor` |

The bounds are explicit size limits under which no machine integer overflows. Rust's overflow
checks are on in every profile, so outside them the code panics rather than wrapping.

**Trusted base.** These proofs rest on:

- Lean's kernel;
- Aeneas's model of Rust;
- Charon's and Aeneas's translation, pinned by version: `scripts/aeneas-extract.sh --check`
  re-runs it and compares the output byte for byte;
- one hand-written model of a Rust library function (`i64::unsigned_abs`, in
  `refinement/Refinement/Extracted/FunsExternal.lean`).

The specification itself uses Lean core only, with no Mathlib. Its headline theorems use no
axiom beyond `propext` and `Quot.sound`; in particular no `Classical.choice`
(`scripts/check-axioms.sh`).

## What this repository leaves out

This repository is the decision algorithm and its proofs. It does not include:

- how reviewer weights and classes are assigned;
- how panels are drawn;
- how parameters are chosen;
- deployment, tuning and abuse-resistance layers.

The theorems are stated so that they hold for any choice of those: every parameter is a free
variable, and every adversarial ballot is arbitrary.

## Vacuity witnesses

A theorem whose hypotheses can never hold together proves nothing. `lean/OpenEngine/Witness/`
gives, for each headline theorem, a concrete instance in which every hypothesis holds (`.wit`).
Where a hypothesis matters, it also gives a counterexample showing the conclusion fails without
it (`.drop_*`).
