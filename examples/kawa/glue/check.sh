#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
mkdir -p "$1"
out="$(cd "$1" && pwd)"
shift
test "$#" = 11
test -f "$1/KAWAPoles.olean"
poles="$(cd "$1" && pwd)"
shift
test -f "$1/KAWALocus.olean"
locus="$(cd "$1" && pwd)"
shift
test -f "$1/KAWAElliptic.olean"
ell="$(cd "$1" && pwd)"
shift
test -f "$1/KAWAYau.olean"
test -f "$1/heatOut/DifferentialGeometry/Analysis/Elliptic/Poisson.olean" || test -d "$1/heatOut/DifferentialGeometry"
test -f "$7/ExamplesAudit.olean"
prior="$poles:$locus:$ell:$ell/regularity:$(cd "$1" && pwd):$(cd "$1/heatOut" && pwd)"
shift
for layer in "$@"; do prior="$prior:$(cd "$layer" && pwd)"; done
export LEAN_PATH="$out:$prior:$LEAN_PATH"
python3 -Bu "$here/build.py" "$out"
tail -1 "$out/GlueAudit.log"
python3 -Bu "$here/clients.py" "$out/public"
python3 -Bu scripts/kawa/replay.py project --roots-file "$here/kernel-modules.txt" --objects "$out" --verbose > "$out/kernel-replay.log" 2>&1 || { tail -18 "$out/kernel-replay.log"; exit 1; }
tail -4 "$out/kernel-replay.log"
