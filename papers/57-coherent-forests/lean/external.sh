#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
file=.lake/full-closure.ndjson
lake env "$(lean --print-prefix)/bin/leanexport" Fidelity -- Coherent.chooseWall Coherent.start Coherent.improve Coherent.coherent Independent.density Independent.singleton Coherent.occ_sub Coherent.occ_in Coherent.occ_out Coherent.occ_occ Coherent.blocked Coherent.forbid Coherent.tight_of_sub Coherent.release Coherent.drop_one Coherent.wall Coherent.inside Coherent.grow Coherent.both Coherent.join Coherent.splitCount Coherent.sparse_sub Coherent.forest Coherent.distinct Coherent.combine Coherent.memDuo Coherent.paint_inside Coherent.paint_other Coherent.addCounts Coherent.two Coherent.finish Coherent.glue Coherent.changed Coherent.changed_step Coherent.forced Coherent.internal Coherent.lift Coherent.few Coherent.pair Coherent.alter_good Coherent.repaint Coherent.confined Coherent.route Coherent.shorter Coherent.flip Coherent.onlyOne Coherent.choosePair Coherent.endpoints Coherent.count_span Coherent.cutDiff Coherent.outside Coherent.safe Coherent.ends Coherent.away Coherent.sumCount Coherent.degree Coherent.small Coherent.restore Coherent.three Coherent.parts Coherent.path > "$file"
sha256sum "$file"
python3 traceExport.py "$file"
bash nanoda.sh "$file"
