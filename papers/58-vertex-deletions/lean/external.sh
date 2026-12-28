#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
file=.lake/full-closure.ndjson
lake env "$(lean --print-prefix)/bin/leanexport" Fidelity -- Stars.impossible Independent.ids Independent.forest Independent.pairs Independent.stars Stars.collect Stars.check Stars.mono Stars.fill Stars.forbid Stars.notOne Stars.connected Stars.opposite Stars.outside Stars.inside Stars.through Stars.count Stars.balance Stars.spanning Stars.L.size Stars.L.trees Stars.R.size Stars.R.trees Stars.simple Stars.verify Stars.zone_0 Stars.zone_1 Stars.wheels > "$file"
sha256sum "$file"
python3 traceExport.py "$file"
bash nanoda.sh "$file"
