#!/usr/bin/env bash
# Lean 4.34.1 via elan. Get the Mathlib cache before running this script.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
sha256sum --check --quiet SHA256SUMS
sha256sum --check --quiet upstream.sha256
if grep -nE '\b(sorry|admit|axiom|native_decide|sorryAx|ofReduceBool|unsafe|implemented_by)\b' \
    Descent.lean Descent/*.lean Local/*.lean Seven.lean Seven/*.lean Tiers.lean Tiers/*.lean Adjacent/*.lean Independent.lean Independent/*.lean ExceptionCase/*.lean Triangle.lean Triangle/*.lean OAI/Combinatorics/SecondNeighborhood/*.lean; then
  echo 'Unexpected proof shortcut or declaration.' >&2
  exit 1
fi
lake build Descent
lake env lean Audit.lean > "$tmp/audit.txt"
diff -u audit.txt "$tmp/audit.txt"
tail -9 "$tmp/audit.txt"
python3 checks.py | diff -u calculations.txt -
echo 'Finite checks matched.'
