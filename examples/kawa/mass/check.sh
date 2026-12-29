#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
mkdir -p "$1"
out="$(cd "$1" && pwd)"
reg="$(cd "$2" && pwd)"
prior="$(cd "$3" && pwd)"
finite="$(cd "$4" && pwd)"
uni="$(cd "$5" && pwd)"
ex="$(cd "$6" && pwd)"
old="$(cd "$7" && pwd)"
export LEAN_PATH="$out:$reg:$prior:$finite:$uni:$ex:$old:$LEAN_PATH"
python3 -Bu "$here/build.py" "$out"
tail -1 "$out/MassAudit.log"
mkdir -p "$out/public"
for f in "$here"/../validation/mass/*.lean
do
  m="$(basename "$f" .lean)"
  lean -R "$(dirname "$f")" -DwarningAsError=true -DautoImplicit=false -DmaxSynthPendingDepth=3 "$f" > "$out/public/$m.log" 2>&1 || { head -18 "$out/public/$m.log"; exit 1; }
  echo "$m passed"
done
python3 -Bu scripts/kawa/replay.py project --roots-file "$here/kernel-modules.txt" --objects "$out" --verbose > "$out/kernel-replay.log" 2>&1 || { tail -18 "$out/kernel-replay.log"; exit 1; }
tail -4 "$out/kernel-replay.log"
