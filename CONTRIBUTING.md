# Contributing

Issues and pull requests are welcome. The maintainers review every pull request and are the only
ones who merge.

## What fits

- Corrections and clarifications to the specification, proofs, implementation or documentation.
- New theorems about the algorithm as specified here, with vacuity witnesses
  (`lean/OpenEngine/Witness/`).
- Simplifications that keep every check green.

Changes to the algorithm itself need an issue first, so the change can be discussed before code
is written.

## Requirements for a pull request

- `scripts/check.sh` passes. That covers Rust fmt, clippy and tests; the extraction check; both
  Lean builds; and the axiom check.
- No `sorry` or `admit`, and no new axioms.
- The specification (`lean/`) uses Lean core only. Mathlib appears only through Aeneas in
  `refinement/`.
- Rust stays inside the subset Aeneas translates: `no_std`, no `unsafe`, `while` loops over
  indices. Any change to `rust/` comes with a re-run of `scripts/aeneas-extract.sh --write` and
  updated refinement proofs.
- A headline theorem comes with a `.wit` showing its hypotheses can hold together, and `.drop_*`
  counterexamples for the hypotheses that matter.
- If a change to `rust/` alters behaviour, a mutant in `mutants.toml` should show the refinement
  proofs catch it (`python3 scripts/mutants.py`).

## License

By contributing you agree that your contribution is licensed under the Apache License 2.0, the
license of this repository.
