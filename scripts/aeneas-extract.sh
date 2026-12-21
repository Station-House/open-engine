#!/usr/bin/env bash
# The extraction gate: `rust/` → Charon → Aeneas → Lean, with no error.
#
#   scripts/aeneas-extract.sh --check   # re-extract in a temp dir; fail on any Charon or Aeneas
#                                     # error or warning, if the output differs from the committed
#                                     # files, or if FunsExternal.lean doesn't match the template
#   scripts/aeneas-extract.sh --write   # the same, then refresh the committed files
#
# The committed output (Aeneas's, never edited by hand):
#   refinement/Refinement/Extracted/Types.lean
#   refinement/Refinement/Extracted/Funs.lean
#   refinement/extraction/FunsExternal_Template.lean   (kept out of the Lean build: it
#       declares the externals as axioms; FunsExternal.lean, hand-written, models each of them)
# A change to the template means a new or changed external: update FunsExternal.lean to match.
# Both modes fail if the generated Types.lean or Funs.lean holds a `sorry`, an `admit` or a
# top-level `axiom`. `--check` also fails unless FunsExternal.lean defines exactly the template's
# externals (the same `@[rust_fun "..."]` strings, each on a `def` of the template axiom's name)
# and holds no `axiom`, `sorry` or `admit`: a text check, no Lean needed.
#
# Pinned toolchain: Aeneas at the `aeneas` rev in refinement/lakefile.toml, and Charon at
# that Aeneas commit's `charon-pin` (CHARON_PIN below). Both must be on PATH (see README).
# Takes a few seconds.
set -euo pipefail

CHARON_PIN=695be3d6292e988eedd8afcb7a709146a0ff4f01

mode="${1:-}"
case "$mode" in
  --check|--write) ;;
  *) echo "usage: $0 --check | --write" >&2; exit 2 ;;
esac

fail() { echo "FAIL: $*" >&2; exit 1; }

root="$(cd "$(dirname "$0")/.." && pwd)"
command -v aeneas >/dev/null 2>&1 && command -v charon >/dev/null 2>&1 ||
  fail "charon and aeneas must be on PATH (pinned versions: see README)"

# the `rev` of the `name = "aeneas"` [[require]] block, not the first `rev` in the file
aeneas_pin="$(awk '/^\[\[/ {f = 0} /^name = "aeneas"$/ {f = 1}
  f && /^rev = / {gsub(/"/, "", $3); print $3; exit}' "$root/refinement/lakefile.toml")"
aeneas_ver="$(aeneas -version 2>&1 | awk '{print $2}')"
charon_ver="$(charon version 2>&1)"
echo "Charon: $charon_ver (pin $CHARON_PIN)"
echo "Aeneas: $aeneas_ver (pin $aeneas_pin, refinement/lakefile.toml)"
[[ "$aeneas_pin" =~ ^[0-9a-f]{40}$ ]] || fail "no 40-hex aeneas rev in refinement/lakefile.toml"
[[ "$aeneas_ver" =~ ^[0-9a-f]{7,40}$ ]] || fail "unexpected \`aeneas -version\` output: $aeneas_ver"
[[ "$aeneas_pin" == "$aeneas_ver"* ]] || fail "Aeneas $aeneas_ver is not the pinned $aeneas_pin"
[[ "$charon_ver" == *"($CHARON_PIN)"* ]] || fail "Charon $charon_ver is not the pinned $CHARON_PIN"

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
sub=Refinement/Extracted

# ANSI escapes and carriage returns out, so the logs can be grepped (no `|| true`: a failing sed
# must fail the gate, not leave an empty log)
clean() { LC_ALL=C sed $'s/\033\\[[0-9;?]*[a-zA-Z]//g' "$1" | LC_ALL=C tr '\r' '\n' >"$2"; }

(cd "$root/rust" &&
  charon cargo --preset=aeneas --dest-file "$tmp/open_engine.llbc") >"$tmp/charon.raw" 2>&1 || {
  cat "$tmp/charon.raw" >&2; fail "Charon"; }
clean "$tmp/charon.raw" "$tmp/charon.log"
if LC_ALL=C grep -Eqi '\[(error|warn[^]]*)\]|^(error|warning)(\[[a-z0-9]+\])?:' "$tmp/charon.log"; then
  cat "$tmp/charon.log" >&2; fail "Charon reported errors or warnings"
fi
[[ -s "$tmp/open_engine.llbc" ]] || fail "Charon wrote no (or an empty) open_engine.llbc"

set +e
aeneas -backend lean -split-files -abort-on-error -no-progress-bar -dest "$tmp/out" -subdir "$sub" \
  "$tmp/open_engine.llbc" >"$tmp/aeneas.raw" 2>&1
status=$?
set -e
clean "$tmp/aeneas.raw" "$tmp/aeneas.log"
pat='\[(error|warn[^]]*)\]|partial file'
if [[ $status -ne 0 ]] || LC_ALL=C grep -Eqi "$pat" "$tmp/aeneas.log"; then
  # with -abort-on-error the first error ends the run (exit 2) with an OCaml backtrace after it
  LC_ALL=C grep -Ei -A4 "$pat|exception|fatal" "$tmp/aeneas.log" | head -n 40 >&2 ||
    tail -n 20 "$tmp/aeneas.log" >&2
  fail "Aeneas reported errors or warnings (exit $status)"
fi
LC_ALL=C grep 'Total execution time' "$tmp/aeneas.log" || true

# exactly these three files, and nothing else anywhere under the output directory
expected="$(printf '%s\n' "$tmp/out/$sub/Funs.lean" "$tmp/out/$sub/FunsExternal_Template.lean" \
  "$tmp/out/$sub/Types.lean" | LC_ALL=C sort)"
generated="$(find "$tmp/out" -type f | LC_ALL=C sort)"
if [[ "$generated" != "$expected" ]]; then
  echo "generated:" >&2; echo "${generated//$tmp\/out\//  }" >&2
  fail "Aeneas generated other files than Types.lean, Funs.lean and FunsExternal_Template.lean"
fi

# Aeneas can leave a space before a line break when wrapping long terms.
# Normalize generated lines identically in both modes, before the byte comparison.
for f in Types.lean Funs.lean; do
  LC_ALL=C sed 's/[[:blank:]]*$//' "$tmp/out/$sub/$f" >"$tmp/trimmed"
  mv "$tmp/trimmed" "$tmp/out/$sub/$f"
done

# no proof holes or axioms in Aeneas's output
holes='(^|[^[:alnum:]_])(sorry|admit)([^[:alnum:]_]|$)|^axiom '
for f in Types.lean Funs.lean; do
  if LC_ALL=C grep -Eqn "$holes" "$tmp/out/$sub/$f"; then
    LC_ALL=C grep -En "$holes" "$tmp/out/$sub/$f" >&2
    fail "the generated $f holds a sorry, an admit or an axiom"
  fi
done

# generated file → committed path
pairs=(
  "$tmp/out/$sub/Types.lean:$root/refinement/$sub/Types.lean"
  "$tmp/out/$sub/Funs.lean:$root/refinement/$sub/Funs.lean"
  "$tmp/out/$sub/FunsExternal_Template.lean:$root/refinement/extraction/FunsExternal_Template.lean"
)

if [[ "$mode" == --write ]]; then
  for p in "${pairs[@]}"; do
    mkdir -p "$(dirname "${p#*:}")"
    cp "${p%%:*}" "${p#*:}"
  done
  echo "OK: wrote the extraction (check FunsExternal.lean against the template: --check, then lake build)"
  exit 0
fi

diffs=0
for p in "${pairs[@]}"; do
  committed="${p#*:}"
  if ! cmp -s "${p%%:*}" "$committed"; then
    echo "DIFFERS: ${committed#"$root"/}" >&2
    diff -u "$committed" "${p%%:*}" | head -n 40 >&2 || true
    diffs=1
  fi
done
if [[ $diffs -ne 0 ]]; then
  fail "the committed extraction is stale; run $0 --write and review the diff"
fi

# FunsExternal.lean models exactly the template's externals: the `@[rust_fun "..."]` strings and
# the declared names, 1-to-1 (a template `axiom NAME` ↔ a `def NAME`), and nothing is assumed
template="$root/refinement/extraction/FunsExternal_Template.lean"
models="$root/refinement/$sub/FunsExternal.lean"
externals() {  # "<rust_fun string> <name>" per declaration of kind $2, sorted
  perl -0777 -ne 'while (/rust_fun\s+"([^"]*)"[^\]]*\]\s*'"$2"'\s+(\S+)/g) { print "$1 $2\n" }' "$1" |
    LC_ALL=C sort
}
want="$(externals "$template" axiom)"
have="$(externals "$models" def)"
n_axioms="$(LC_ALL=C grep -c '^axiom ' "$template" || true)"
n_defs="$(LC_ALL=C grep -c '^def ' "$models" || true)"
[[ -n "$want" ]] || fail "no externals parsed from ${template#"$root"/}"
if [[ "$(printf '%s\n' "$want" | wc -l)" -ne "$n_axioms" ]]; then
  fail "the template has $n_axioms axioms, but not each with a @[rust_fun] the gate can parse"
fi
if [[ "$want" != "$have" || "$n_defs" -ne "$n_axioms" ]]; then
  diff -u <(printf '%s\n' "$want") <(printf '%s\n' "$have") >&2 || true
  fail "FunsExternal.lean doesn't model the template's externals 1-to-1 ($n_axioms in the template, $n_defs defs)"
fi
if LC_ALL=C grep -Eqn "$holes" "$models"; then
  LC_ALL=C grep -En "$holes" "$models" >&2
  fail "FunsExternal.lean holds an axiom, a sorry or an admit"
fi
echo "OK: Charon and Aeneas extract open-engine with no error or warning, identical to the committed files; FunsExternal.lean models the template's $n_axioms externals"
