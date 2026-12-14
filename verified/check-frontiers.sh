#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
if grep -nE '\b(sorry|admit|axiom|native_decide|sorryAx|ofReduceBool)\b' Frontiers.lean Frontiers/*.lean Stars/Average.lean; then
  exit 1
fi
lake build Frontiers
lake env lean FrontierAudit.lean > "$tmp"
diff -u frontiers-audit.txt "$tmp"
tail -1 "$tmp"
