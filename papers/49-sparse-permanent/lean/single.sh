#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake env "$(lean --print-prefix)/bin/leanexport" Fidelity -- Independent.sparse_permanent | python3 single.py
