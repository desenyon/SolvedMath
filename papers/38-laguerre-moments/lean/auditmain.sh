#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
lake env "$(lean --print-prefix)/bin/leanexport" Laguerre -- Lag.eriksson_7_3 | python3 traceMain.py
