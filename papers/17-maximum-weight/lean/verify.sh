#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if grep -Enw 'sorry|admit|axiom|native_decide|unsafe|sorryAx|implemented_by|extern' Extreme.lean Weight/*.lean Extreme/*.lean; then
  echo "Disallowed proof shortcut in the library" >&2
  exit 1
fi
lake build
lake env lean Audit.lean
lake env bash local-replay.sh
