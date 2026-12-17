#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
export LEAN_PATH="$(lake env printenv LEAN_PATH):$src"
cd "$src"
modules=(Slope Eliminate FiniteDual Expansion Interior Third Spread Shortfall Decrease Minimum Improved)
if grep -nE '\b(sorry|admit|axiom|native_decide|sorryAx|ofReduceBool|unsafe|implemented_by)\b' "${modules[@]/%/.lean}"; then
  exit 1
fi
for m in "${modules[@]}"; do
  lean -o "$m.olean" "$m.lean" >"$m.log" 2>&1 || { cat "$m.log";exit 1; }
  if [[ -s "$m.log" ]]; then cat "$m.log";exit 1;fi
  printf 'Compiled %s\n' "$m"
done
leanchecker -v --fresh Improved >kernel-fresh.txt 2>&1 &
fresh=$!
leanchecker -v "${modules[@]}" >kernel-local.txt 2>&1 &
local_replay=$!
lean Inspect.lean > proof-audit.txt
tail -8 proof-audit.txt
wait "$local_replay"
cat kernel-local.txt
wait "$fresh"
cat kernel-fresh.txt
echo 'All kernel replays passed.'
