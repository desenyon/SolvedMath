#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
cd "${1:-$src/../directed-triangles}"
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT
lake build Triangle.Weighted Mathlib.Tactic.Linarith
export LEAN_PATH="$stage:$(lake env printenv LEAN_PATH)"
export PATH="$(lake env printenv PATH)"
cp "$src"/{Audit,Missing,Packing}.lean "$stage/"
cd "$stage"
for m in Missing Packing; do
  if grep -nE '\b(sorry|admit|axiom|native_decide|sorryAx|ofReduceBool|unsafe|implemented_by)\b' "$m.lean"; then exit 1; fi
  lean -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean"
done
lean Audit.lean > result.txt
leanchecker -v Missing Packing
leanchecker -v --fresh Packing
diff -u "$src/audit.txt" result.txt
tail -1 result.txt
