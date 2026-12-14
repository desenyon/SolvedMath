#!/usr/bin/env bash
# Install the pinned toolchain and run lake exe cache get before the first run.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if grep -nE '\b(sorry|admit|axiom|native_decide|sorryAx|ofReduceBool)\b' *.lean Stars/*.lean Ramsey/*.lean; then
  echo 'Review the flagged proof source before continuing.' >&2
  exit 1
fi
lake build Stars Ramsey
lake env lean Audit.lean > "$tmp/audit.txt"
lake env lean RamseyAudit.lean > "$tmp/ramsey-audit.txt"
for f in audit.txt ramsey-audit.txt; do
    diff -u "$f" "$tmp/$f"
    grep 'depends on axioms' "$tmp/$f"
done
