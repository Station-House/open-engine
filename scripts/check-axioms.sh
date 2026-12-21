#!/usr/bin/env bash
# Axiom check. The specification's headline theorems may use only `propext` and `Quot.sound`
# (no `Classical.choice`, no `sorryAx`); the refinement theorems may use only Lean's three standard
# axioms (`propext`, `Classical.choice`, `Quot.sound`). Run after `lake build` in lean/ and refinement/.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
fail() { echo "FAIL: $*" >&2; exit 1; }

check() {  # dir file allowed-regex expected-count
  local out n bad
  out="$(cd "$root/$1" && lake env lean "$root/scripts/$2" 2>&1)"
  n="$(grep -c "depends on axioms" <<<"$out" || true)"
  [[ "$n" -eq "$4" ]] || { echo "$out" >&2; fail "$2: expected $4 axiom reports, got $n"; }
  bad="$(grep "depends on axioms" <<<"$out" | sed -E 's/.*\[(.*)\].*/\1/' | tr ',' '\n' |
    sed 's/^ *//' | grep -Ev "^($3)$" || true)"
  [[ -z "$bad" ]] || { echo "$out" >&2; fail "$2: disallowed axioms: $(sort -u <<<"$bad" | tr '\n' ' ')"; }
  grep -q "does not depend on any axioms" <<<"$out" && fail "$2: a theorem depends on no axioms (unexpected)"
  echo "OK: $2: $n theorems, axioms within {$3}"
}

check lean SpecAxioms.lean 'propext|Quot\.sound' 37
check refinement RefinementAxioms.lean 'propext|Classical\.choice|Quot\.sound' 10
