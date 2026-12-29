#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
mkdir -p "$1"
out="$(cd "$1" && pwd)"
shift
test "$#" = 12
prior=""
for item in "$@"; do
  path="$(cd "$item" && pwd)"
  prior="$prior$path:"
  if test -f "$path/KAWAElliptic.olean"; then prior="$prior$path/regularity:"; fi
  if test -f "$path/KAWAYau.olean"; then prior="$prior$path/heatOut:"; fi
done
export LEAN_PATH="$out:$prior$LEAN_PATH"
check_scope() {
  local dir="$1"
  local name="$2"
  "${LEAN_EXE:-lean}" -R "$src/$dir" -DwarningAsError=true -DautoImplicit=false -DmaxSynthPendingDepth=3 -o "$out/$name.olean" "$src/$dir/$name.lean" > "$out/$name.log" 2>&1 || { head -20 "$out/$name.log"; exit 1; }
  cat "$out/$name.log"
}
check_scope compat SolverScope
check_scope selection FiniteReduction
printf '%s\n' SolverScope FiniteReduction > "$out/scope-modules.txt"
python3 -Bu scripts/kawa/replay.py project --roots-file "$out/scope-modules.txt" --objects "$out" --verbose > "$out/scope-replay.log" 2>&1 || { tail -16 "$out/scope-replay.log"; exit 1; }
tail -4 "$out/scope-replay.log"
