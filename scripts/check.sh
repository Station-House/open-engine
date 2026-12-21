#!/usr/bin/env bash
# Every check, in order. Needs elan (Lean), cargo, and charon/aeneas on PATH for the extraction.
# The mutant kill check (scripts/mutants.py, several minutes) is separate.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
(cd "$root/rust" && cargo fmt --check && cargo clippy --all-targets -- -D warnings && cargo test -q)
"$root/scripts/aeneas-extract.sh" --check
(cd "$root/lean" && lake build)
(cd "$root/refinement" && lake build)
"$root/scripts/check-axioms.sh"
if grep -rnE '(^|[^[:alnum:]_])(sorry|admit)([^[:alnum:]_]|$)' "$root/lean/OpenEngine" "$root/refinement/Refinement"; then
  echo "FAIL: a proof hole" >&2; exit 1
fi
echo "OK: all checks passed"
