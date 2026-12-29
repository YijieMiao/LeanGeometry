#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
mkdir -p "$1"
out="$(cd "$1" && pwd)"
ex="$(cd "$2" && pwd)"
old="$(cd "$3" && pwd)"
export LEAN_PATH="$out:$ex:$old:$LEAN_PATH"
python3 -Bu "$here/build.py" "$out"
tail -1 "$out/UniformAudit.log"
mkdir -p "$out/individual"
for f in "$here"/../validation/individual/*.lean "$here"/../validation/CheckAllRoots.lean "$here"/../validation/ProofPaths.lean
do
  m="$(basename "$f" .lean)"
  lean -R "$(dirname "$f")" -DwarningAsError=true -DautoImplicit=false -DmaxSynthPendingDepth=3 "$f" > "$out/individual/$m.log" 2>&1 || { head -18 "$out/individual/$m.log"; exit 1; }
  echo "$m passed through KAWASection35"
done
