#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
file=.lake/full-closure.ndjson
lake env "$(lean --print-prefix)/bin/leanexport" Fidelity -- Shift.wheel Independent.same Independent.cuts Independent.allowed Independent.configuration Independent.criterion Shift.coord Shift.along Shift.of_full Shift.list_tree Shift.by_ports Shift.no_repeat Shift.forced Shift.onto Shift.across Shift.along_col Shift.suffice Shift.unit Shift.cancel Shift.total Shift.need Shift.down Shift.pack_inj Shift.row Shift.col Shift.split Shift.regroup Shift.arrange Shift.occupied Shift.boundary Shift.find Shift.inside Shift.connected > "$file"
sha256sum "$file"
python3 traceExport.py "$file"
bash nanoda.sh "$file"
