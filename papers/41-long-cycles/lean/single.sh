#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake env "$(lean --print-prefix)/bin/leanexport" Fidelity -- Independent.sharp_cycles | python3 single.py
