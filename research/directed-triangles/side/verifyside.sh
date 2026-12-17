#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
export LEAN_PATH="$(lake env printenv LEAN_PATH):$src"
cd "$src"
modules=(Columns Chart Evaluation Constraints Branch Admissible Atlas LabelFive Group00 Group01 Group02 Group03 Group04 Group05 Group06 Group07 Group08 Group09 Group10 Catalog SixSide Successors)
if grep -nE '\b(sorry|admit|axiom|native_decide|sorryAx|ofReduceBool|unsafe|implemented_by)\b' "${modules[@]/%/.lean}"; then
  exit 1
fi
build_module() {
  local m="$1"
  lean -o "$m.olean" "$m.lean" >"$m.log" 2>&1 || { cat "$m.log";exit 1; }
  if [[ -s "$m.log" ]]; then cat "$m.log";exit 1;fi
  printf 'Compiled %s\n' "$m"
}
for m in "${modules[@]:0:8}"; do build_module "$m"; done
for ((start=8;start<19;start+=3)); do
  jobs=()
  for ((j=start;j<start+3 && j<19;j++)); do
    LEAN_NUM_THREADS=1 build_module "${modules[j]}" &
    jobs+=("$!")
  done
  for job in "${jobs[@]}"; do wait "$job"; done
done
for m in "${modules[@]:19}"; do build_module "$m"; done
leanchecker -v --fresh Successors >side-fresh.txt 2>&1 &
fresh=$!
leanchecker -v "${modules[@]}" >side-local.txt 2>&1 &
local_replay=$!
lean AuditSide.lean > side-audit.txt
tail -4 side-audit.txt
wait "$local_replay"
cat side-local.txt
wait "$fresh"
cat side-fresh.txt
echo 'All kernel replays passed.'
