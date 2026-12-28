#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
file=.lake/full-closure.ndjson
lake env "$(lean --print-prefix)/bin/leanexport" Fidelity -- Paint.painting Independent.accounting Independent.full Independent.convert Independent.weighted Independent.online Paint.strategy Paint.live_move Paint.room Paint.select Paint.independent Paint.extends_plan Paint.advance Paint.respond Paint.blocked Paint.obstruction Paint.shifted Paint.minimum_indep > "$file"
sha256sum "$file"
python3 traceExport.py "$file"
bash nanoda.sh "$file"
