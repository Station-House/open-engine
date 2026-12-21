-- Hand-written: models of the Rust library functions that `open-engine` calls and that the
-- pinned Aeneas library doesn't model. Aeneas's template, which declares each as an axiom, is
-- `refinement/extraction/FunsExternal_Template.lean`; `scripts/aeneas-extract.sh --check` fails
-- when it changes, and unless this file defines exactly the template's externals (the same
-- `@[rust_fun]` strings and names, one `def` each) with no axiom declaration or proof hole.
--
-- These are trusted base: the refinement proofs hold of the Rust code only if each model returns
-- what the Rust function returns. Each is a definition (not an axiom); the comment on each says
-- why it's faithful.
module
public import Aeneas
public import Refinement.Extracted.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false
open open_engine

/-- `i64::unsigned_abs`: `|x|` as a `u64`. It never overflows (`|i64::MIN| = 2^63 < 2^64`), so
    `BitVec.ofNat` doesn't wrap. -/
@[rust_fun "core::num::{i64}::unsigned_abs"]
def core.num.I64.unsigned_abs (x : Std.I64) : Result Std.U64 :=
  ok ⟨BitVec.ofNat _ x.val.natAbs⟩
