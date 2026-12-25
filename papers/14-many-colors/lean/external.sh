#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
file=.lake/many-closure.ndjson
lake env "$(lean --print-prefix)/bin/leanexport" Many -- Palette.forbidden_iff Palette.maximum Palette.limit \
  Cube.many_lower Many.factors Many.profile Many.partition Many.expose Many.allGraphs \
  Many.upper Many.sandwich Many.asymptotic Many.limit > "$file"
lake check --paranoid --from-export "$file"
