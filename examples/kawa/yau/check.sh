#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
mkdir -p "$1"
out="$(cd "$1" && pwd)"
shift
test "$#" = 7
test -f "$1/KAWAMass.olean"
test -f "$6/ExamplesAudit.olean"
python3 -Bu "$here/heat-build.py" "$out" > "$out/heat.log" 2>&1 || { tail -20 "$out/heat.log";exit 1; }
python3 "$here/heat-merge.py" "$out/heatOut" "$6"
prior=""
for layer in "$@"; do prior="$prior:$(cd "$layer" && pwd)"; done
export LEAN_PATH="$out:$out/heatOut$prior:$LEAN_PATH"
python3 -Bu "$here/build.py" "$out"
tail -1 "$out/YauAudit.log"
python3 -Bu "$here/clients.py" "$out/public"
python3 -Bu scripts/kawa/replay.py project --roots-file "$here/kernel-modules.txt" --objects "$out" --verbose > "$out/kernel-replay.log" 2>&1 || { tail -18 "$out/kernel-replay.log"; exit 1; }
tail -4 "$out/kernel-replay.log"
