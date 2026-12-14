#!/usr/bin/env bash
# Run from this directory with the pinned Lean toolchain and bubblewrap.
set -euo pipefail
lake exe cache get Mathlib.Analysis.SpecialFunctions.Integrals.Basic \
  Mathlib.Analysis.SpecialFunctions.Sqrt Mathlib.Analysis.SpecialFunctions.Pow.Deriv \
  Mathlib.Analysis.SpecialFunctions.Log.Deriv Mathlib.Tactic.FieldSimp \
  Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Positivity \
  Mathlib.Tactic.Ring Mathlib.Tactic.IntervalCases
lake comparator --config comparator.json --paranoid
lake env lean Audit.lean
