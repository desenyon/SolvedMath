#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
export LEAN_PATH="$(lake env printenv LEAN_PATH):$src"
cd "$src"
modules=(TwoParts Reweight Retained Replacement OneVertex Compression ThresholdSum Heavy ProductBound Absorption PairMass PairScore MergeLimits Merged)
if grep -nE '\b(sorry|admit|axiom|native_decide|sorryAx|ofReduceBool|unsafe|implemented_by)\b' "${modules[@]/%/.lean}"; then
  exit 1
fi
for m in "${modules[@]}"; do
  lean -o "$m.olean" "$m.lean" >"$m.log" 2>&1 || { cat "$m.log";exit 1; }
  if [[ -s "$m.log" ]]; then cat "$m.log";exit 1;fi
  printf 'Compiled %s\n' "$m"
done
leanchecker -v --fresh Merged >merge-fresh.txt 2>&1 &
fresh=$!
leanchecker -v "${modules[@]}" >merge-local.txt 2>&1 &
local_replay=$!
lean AuditMerge.lean > merge-audit.txt
tail -4 merge-audit.txt
wait "$local_replay"
cat merge-local.txt
wait "$fresh"
cat merge-fresh.txt
echo 'All kernel replays passed.'
