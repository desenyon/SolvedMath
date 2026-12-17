#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
export LEAN_PATH="$(lake env printenv LEAN_PATH):$src"
cd "$src"
modules=(Backward Targets Depth TwoSteps Missed Footprint Internal JointSets FourTip TipBudget Incidence ExcludeTip Pruning SplitCycle SplitCost ExcludeSplit CrossLimits Combined)
if grep -nE '\b(sorry|admit|axiom|native_decide|sorryAx|ofReduceBool|unsafe|implemented_by)\b' "${modules[@]/%/.lean}"; then
  exit 1
fi
for m in "${modules[@]}"; do
  lean -o "$m.olean" "$m.lean" >"$m.log" 2>&1 || { cat "$m.log";exit 1; }
  if [[ -s "$m.log" ]]; then cat "$m.log";exit 1;fi
  printf 'Compiled %s\n' "$m"
done
leanchecker -v --fresh Combined >cross-fresh.txt 2>&1 &
fresh=$!
leanchecker -v "${modules[@]}" >cross-local.txt 2>&1 &
local_replay=$!
lean AuditCross.lean > cross-audit.txt
tail -4 cross-audit.txt
wait "$local_replay"
cat cross-local.txt
wait "$fresh"
cat cross-fresh.txt
echo 'All kernel replays passed.'
