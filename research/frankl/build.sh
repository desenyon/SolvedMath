#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:$(lake env printenv LEAN_PATH)"
mods=(Frankl.Base Kit Dyadic Round Tensor Variance Bound Monotone Mass Separate Mix Universal Minimum Crossing Projection Delete Restriction Repair Charges Accounting Crown TwoFifths LocalCost Density Blocks Boxes Clash DeletionTest AllRows Lower Switch Saving Equality Triggers Overlap Direction Saturation Triple Extremes Sevenths PairGap Flat Pad Bottom Avoid TwoLaws Blend Everywhere Descent Crossings Layers Linear FiniteTests Balance Normalized Deterministic EightRows Palette ProductRows TwoBoxes Attach Columns Scale SmallLaws FixedShare Matrix Dual Targets Optimize Transfer Frontier LimitCases Payments Fill Surplus Payout Relabel Adapt RangeLaw Sharp Remainder Truncation OneTrace UnitCost Unpaid SupportLoss ThreeTwins CubeSplit CubeCount EdgeMass PowerRows CubeRate LocalEdges Sparse Subcube EdgeClasses Interior LocalRate Faces Components Partners Blocked Simultaneous JointFace TightSlice SliceMatching ProfileMatching CoveringCheck TopPairs)
for m in "${mods[@]}";do
  src=${m//.//}
  if grep -nE '\b(sorry|admit|axiom|native_decide|sorryAx|ofReduceBool|unsafe|implemented_by)\b' "$src.lean"; then exit 1;fi
  lean -DautoImplicit=false -o "$src.olean" "$src.lean" >"$src.log" 2>&1 || { cat "$src.log";exit 1; }
  if [[ -s "$src.log" ]];then cat "$src.log";exit 1;fi
  echo "Compiled $m"
done
leanchecker -v --fresh TopPairs >fresh.txt 2>&1 &
fresh=$!
leanchecker -v "${mods[@]}" >local.txt 2>&1 &
localcheck=$!
lean Audit.lean >result.txt || { cat result.txt; exit 1; }
tail -1 result.txt
wait "$localcheck"
cat local.txt
wait "$fresh"
cat fresh.txt
echo 'Both kernel replays passed.'
