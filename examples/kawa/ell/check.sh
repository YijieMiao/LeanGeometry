#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
mkdir -p "$1"
out="$(cd "$1" && pwd)"
shift
test "$#" = 8
test -f "$1/KAWAYau.olean"
test -f "$1/heatOut/DifferentialGeometry/Analysis/Elliptic/Poisson.olean" || test -d "$1/heatOut/DifferentialGeometry"
test -f "$7/ExamplesAudit.olean"
python3 -Bu "$here/legendre.py" "$out" "$1/heatOut"
prior="$out/regularity:$(cd "$1" && pwd):$(cd "$1/heatOut" && pwd)"
shift
for layer in "$@"; do prior="$prior:$(cd "$layer" && pwd)"; done
export LEAN_PATH="$out:$prior:$LEAN_PATH"
python3 -Bu "$here/build.py" "$out"
tail -1 "$out/EllipticAudit.log"
python3 -Bu "$here/clients.py" "$out/public"
python3 -Bu scripts/kawa/replay.py project --roots-file "$here/kernel-modules.txt" --objects "$out" --verbose > "$out/kernel-replay.log" 2>&1 || { tail -18 "$out/kernel-replay.log"; exit 1; }
tail -4 "$out/kernel-replay.log"
