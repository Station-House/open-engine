# open-engine

A robust consensus algorithm with a machine-checked specification, proofs of its guarantees, and
a reference implementation proved equal to the specification.

A panel of reviewers scores a proposal on several criteria. The algorithm turns the scores into:

- a **score per criterion**: the weighted median of the panel's ballots;
- a **priority** for ordering proposals, with clipped side signals: community votes, optional
  features and age;
- a **gate**: a yes/no decision that needs an impact floor, support spread across reviewer
  classes (no single class can carry it), and human support.

Every guarantee is a Lean theorem, stated against an arbitrary adversary that knows the
algorithm and every parameter. Some examples:

- **Honest bounds.** While an adversary holds less than half the weight, the median stays
  between two quantiles of the honest ballots alone.
- **Monotonicity.** Raising an honest score never lowers the score, the priority or the rank,
  and never fails a passing gate.
- **Clipped signals.** No volume of votes moves a priority by more than twice the vote clip.
- **Rank and gate margins.** The adversary can only change outcomes that were already close in
  the honest-only computation, by a margin the theorems compute.
- **Panel tails.** These bound the chance that a randomly drawn panel holds `t` or more
  adversaries.

[`docs/design.md`](docs/design.md) explains the model, every theorem in plain words, and what is
assumed.

## A worked example

Five reviewers score one proposal on a 0–100 scale. Every step below is checked by `decide` in
[`lean/OpenEngine/Example.lean`](lean/OpenEngine/Example.lean). The numbers are arbitrary.

| Reviewer | Weight | Impact | Clarity | Supports |
|---|---|---|---|---|
| 1 | 1 | 70 | 50 | yes |
| 2 | 1 | 80 | 40 | yes |
| 3 | 2 | 65 | 55 | yes |
| 4 | 1 | 90 | 45 | yes |
| 5 | 1 | 20 | 90 | no |

1. **Score per criterion.** The weighted median of impact is 65: half the weight (3 of 6) is at
   or below 65. Clarity's median is 50.
2. **The adversary's reach.** Suppose reviewer 5 is adversarial. Without them the impact median
   would be 70. They moved it by 5, but only within the honest reviewers' own scores. That
   containment is the honest-bounds theorem.
3. **Priority.**
   - With criterion weights 60 and 40, `Base = ⌊(60·65 + 40·50) / 100⌋ = 59`.
   - Seven net up-votes add community interest `min(10, 2·log2 8) = 6`.
   - An age of 3 adds `min(3, 5) = 3`.
   - So `P = 68`.
   - A million up-votes would add at most the clip, 10.
4. **Rank.** Against two other proposals with priorities 70 and 50, one is ahead.
5. **Gate** at the illustrative tier (`q = 1/2`, `c = 1/4`, `h = 1/8`, `τ = 60`, `ρ = 1/4`):
   - The impact floor `Q_{1/4} = 65` clears `τ = 60`.
   - Support comes from three classes: reviewers 1 and 2 together, reviewer 3 alone, and
     reviewers 4 and 5 as one non-human class. Each class is capped at a quarter of the seats.
     The capped total meets the quorum, and human support meets its term.
   - So the gate passes.
   - A single class holding every seat could not pass on its own, however unanimous.

## Layout

| Path | What |
|---|---|
| `lean/OpenEngine/` | The specification and its proofs. Lean core only, no Mathlib. |
| `lean/OpenEngine/Example.lean` | The worked example above, checked. |
| `lean/OpenEngine/Witness/` | Vacuity witnesses: each headline theorem's hypotheses hold together in a concrete instance, and dropping a hypothesis breaks the conclusion. |
| `rust/` | The reference implementation (`no_std`, no `unsafe`, no dependencies). |
| `refinement/` | The Charon/Aeneas translation of `rust/` to Lean, and the proofs that each Rust function equals its specification. |
| `scripts/` | Extraction, axiom check, mutant kill check, and `check.sh` to run everything. |

## Building and checking

You need:

- [elan](https://github.com/leanprover/elan): each Lean package pins `leanprover/lean4:v4.36.0` in its `lean-toolchain`;
- a stable Rust toolchain;
- for the extraction check only: [Charon](https://github.com/AeneasVerif/charon) and
  [Aeneas](https://github.com/AeneasVerif/aeneas), at the pinned commits below.

```sh
(cd rust && cargo test)              # the reference implementation
(cd lean && lake build)              # the specification, proofs and witnesses
(cd refinement && lake build)        # the refinement proofs (fetches Aeneas and Mathlib)
scripts/check-axioms.sh              # no sorry, no unexpected axioms
scripts/check.sh                     # everything above, plus fmt, clippy and the extraction
python3 scripts/mutants.py           # every mutant of the Rust code breaks a refinement proof
```

**Pinned commits:**
- Aeneas: `fb44cb400eb6bfe7dce97422ebe8fa748b7e4f9b` (also in `refinement/lakefile.toml`);
- Charon: `695be3d6292e988eedd8afcb7a709146a0ff4f01`.

## What is proved, and what is trusted

- The specification's headline theorems use no axiom beyond `propext` and `Quot.sound`. In
  particular they don't use `Classical.choice`.
- The refinement theorems show that the Rust functions return exactly the specification's
  values, under explicit size bounds that rule out integer overflow.
- **The trusted base:**
  - Lean's kernel;
  - Aeneas's model of Rust;
  - the Charon/Aeneas translation (re-run and compared byte for byte by
    `scripts/aeneas-extract.sh --check`);
  - one hand-written model of a Rust library function
    (`refinement/Refinement/Extracted/FunsExternal.lean`).

## Scope

This repository is the decision algorithm and its proofs. Every parameter in it is a free
variable; the concrete values in examples and tests are arbitrary, chosen for illustration.

Deployment, tuning and abuse-resistance layers are not part of this repository.

## Contributing and security

Issues and pull requests are welcome: see [CONTRIBUTING.md](CONTRIBUTING.md). To report a flaw
in a proof, the implementation or the algorithm's guarantees, see [SECURITY.md](SECURITY.md).

## License

Apache-2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
