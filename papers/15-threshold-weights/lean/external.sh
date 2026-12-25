#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
file=.lake/ptf-closure.ndjson
lake env "$(lean --print-prefix)/bin/leanexport" Weight -- Weight.sharp Weight.sharp_gate Weight.gate_min Weight.gate_spec Weight.worst_spec Weight.worst_min Weight.upper Weight.Colors.construction Weight.Colors.hard_large > "$file"
lake check --paranoid --from-export "$file"
