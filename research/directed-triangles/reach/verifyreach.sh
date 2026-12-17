#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
export LEAN_PATH="$(lake env printenv LEAN_PATH):$src"
cd "$src"
if grep -nE '\b(sorry|admit|axiom|native_decide|sorryAx|ofReduceBool|unsafe|implemented_by)\b' Reach.lean Separator.lean CutWeight.lean; then
  exit 1
fi
for m in Reach Separator CutWeight; do
  lean -o "$m.olean" "$m.lean" >"$m.log" 2>&1 || { cat "$m.log";exit 1; }
  if [[ -s "$m.log" ]]; then cat "$m.log";exit 1;fi
  printf 'Compiled %s\n' "$m"
done
leanchecker -v Reach Separator CutWeight >reach-kernel.txt 2>&1
cat reach-kernel.txt
lean AuditReach.lean > reach-audit.txt
tail -3 reach-audit.txt
