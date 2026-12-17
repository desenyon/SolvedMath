#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
export LEAN_PATH="$(lake env printenv LEAN_PATH):$src"
cd "$src"
modules=(Slope Eliminate FiniteDual Expansion Interior Third Spread Shortfall Decrease Minimum Improved Threshold Circle Realize Least Response Levels Paths Contrast Discount Separation Indivisible Forks Reduction Density Shortcut Three Classify Small Size FinalForm Boundary Concentration Joint Budget Neutrals Gap Single FourSet Residual PairWeights Narrow Sides CoverCost SinkCost Escape TwoLayers ManyTargets FourAside EightFrame Return Order Nine Frontier Anchor Geometry Pigeon Rules Emit Driver Refutation Ten SortFour Labels WideCase ThinCase TenGraph TenHits SignedRows Pins WitnessTerm ClauseRule ClauseProof WideProof ThinProof Eleven)
if grep -nE '\b(sorry|admit|axiom|native_decide|sorryAx|ofReduceBool|unsafe|implemented_by)\b' "${modules[@]/%/.lean}"; then
  exit 1
fi
for m in "${modules[@]}"; do
  lean -o "$m.olean" "$m.lean" >"$m.log" 2>&1 || { cat "$m.log";exit 1; }
  if [[ -s "$m.log" ]]; then cat "$m.log";exit 1;fi
  printf 'Compiled %s\n' "$m"
done
leanchecker -v --fresh Eleven >kernel-fresh.txt 2>&1 &
fresh=$!
leanchecker -v "${modules[@]}" >kernel-local.txt 2>&1 &
local_replay=$!
lean Inspect.lean > previous-audit.txt &
old_audit=$!
lean Review.lean > strict-audit.txt &
strict_audit=$!
lean Examine.lean > bounds-audit.txt
lean Validate.lean > sides-audit.txt &
sides_audit=$!
lean AuditNine.lean > nine-audit.txt &
nine_audit=$!
lean AuditTen.lean > proof-audit.txt
wait "$nine_audit"
wait "$sides_audit"
wait "$strict_audit"
wait "$old_audit"
tail -8 proof-audit.txt
wait "$local_replay"
cat kernel-local.txt
wait "$fresh"
cat kernel-fresh.txt
echo 'All kernel replays passed.'
