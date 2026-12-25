#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
file=.lake/full-closure.ndjson
lake env "$(lean --print-prefix)/bin/leanexport" Extreme -- Extreme.sharp Extreme.exact_max Extreme.eventual_lower Extreme.loglog_lower Extreme.loglog_upper Extreme.finite_lower Extreme.upper_log Extreme.Alphabet.amplitude Extreme.Scheme.spike Weight.gate_spec Weight.gate_min Weight.worst_spec Weight.worst_min Weight.upper > "$file"
lake check --paranoid --from-export "$file"
