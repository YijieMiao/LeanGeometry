#!/usr/bin/env bash
set -euo pipefail
bundle="$(cd "$(dirname "$0")" && pwd)"
cd "$bundle/../.."
unset EX_RESUME HEAT_RESUME
work="$(mktemp -d)"
printf 'KAWA client outputs and logs in %s\n' "$work"
lake build --wfail @ @/LeanGeometryTests
lake env lean -DautoImplicit=false -DwarningAsError=true -DmaxSynthPendingDepth=3 "$bundle/validation/RootAudit.lean" > "$work/root.log"
tail -1 "$work/root.log"
lake env bash "$bundle/supplement/check.sh" "$work/flow"
lake env bash "$bundle/examples/check.sh" "$work/models" "$work/flow"
lake env bash "$bundle/uniformization/check.sh" "$work/uniform" "$work/models" "$work/flow"
lake env bash "$bundle/finite/check.sh" "$work/finite" "$work/uniform" "$work/models" "$work/flow"
lake env bash "$bundle/null/check.sh" "$work/null" "$work/finite" "$work/uniform" "$work/models" "$work/flow"
lake env bash "$bundle/reg/check.sh" "$work/reg" "$work/null" "$work/finite" "$work/uniform" "$work/models" "$work/flow"
lake env bash "$bundle/mass/check.sh" "$work/mass" "$work/reg" "$work/null" "$work/finite" "$work/uniform" "$work/models" "$work/flow"
lake env bash "$bundle/yau/check.sh" "$work/yau" "$work/mass" "$work/reg" "$work/null" "$work/finite" "$work/uniform" "$work/models" "$work/flow"
lake env bash "$bundle/ell/check.sh" "$work/ell" "$work/yau" "$work/mass" "$work/reg" "$work/null" "$work/finite" "$work/uniform" "$work/models" "$work/flow"
lake env bash "$bundle/locus/check.sh" "$work/locus" "$work/ell" "$work/yau" "$work/mass" "$work/reg" "$work/null" "$work/finite" "$work/uniform" "$work/models" "$work/flow"
lake env bash "$bundle/poles/check.sh" "$work/poles" "$work/locus" "$work/ell" "$work/yau" "$work/mass" "$work/reg" "$work/null" "$work/finite" "$work/uniform" "$work/models" "$work/flow"
lake env bash "$bundle/glue/check.sh" "$work/glue" "$work/poles" "$work/locus" "$work/ell" "$work/yau" "$work/mass" "$work/reg" "$work/null" "$work/finite" "$work/uniform" "$work/models" "$work/flow"
lake env bash "$bundle/validation/check-scope.sh" "$work/scope" "$work/glue" "$work/poles" "$work/locus" "$work/ell" "$work/yau" "$work/mass" "$work/reg" "$work/null" "$work/finite" "$work/uniform" "$work/models" "$work/flow"
