#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
out="$1"
out="$(cd "$out" && pwd)"
mkdir -p "$out/public"
for m in SphereFlowClient TorusFlowClient DiscFlowClient ProductFlowClient RuledFlowClient SphereTransportClient TransferModelsClient PlaneAdaptedDualityClient
do
  sed -E 's/^import (SphereFlow|TorusFlow|DiscFlow|ProductFlow|RuledCorrection|SphereTransport|DiscTransfer|TorusTransfer)$/import KAWAExamples/' "$here/$m.lean" | awk '$0=="import KAWAExamples" && seen++ {next} {print}' > "$out/public/$m.lean"
  grep -q '^import KAWAExamples$' "$out/public/$m.lean"
  lean -R "$out/public" -DwarningAsError=true -DautoImplicit=false -DmaxSynthPendingDepth=3 "$out/public/$m.lean" > "$out/public/$m.log" 2>&1 || { head -20 "$out/public/$m.log";exit 1; }
  echo "$m through KAWAExamples passed"
done
