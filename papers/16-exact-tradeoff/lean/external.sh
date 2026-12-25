#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
file=.lake/higher-closure.ndjson
lake env "$(lean --print-prefix)/bin/leanexport" Higher -- Higher.beigel Higher.root Higher.range_le Higher.uniform Higher.linear Higher.tradeoff Higher.sized Higher.construction Higher.Book.hard Higher.obstruction Higher.forced Higher.symm_poly Higher.Low.extend > "$file"
lake check --paranoid --from-export "$file"
