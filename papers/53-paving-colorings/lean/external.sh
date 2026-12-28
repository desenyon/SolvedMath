#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
file=.lake/full-closure.ndjson
lake env "$(lean --print-prefix)/bin/leanexport" Fidelity -- Joint.synchronize Joint.bound Joint.pair Joint.coherent Independent.rank Independent.class_diff Independent.coloring Joint.improve Joint.extend Joint.common Joint.bad Joint.Sparse.shared Joint.Sparse.inside Joint.Sparse.exit Joint.Sparse.unique Joint.start Joint.Full.find Joint.Full.permute Joint.swapped Joint.unchanged Joint.Sparse.partner Joint.Sparse.donor Joint.many Joint.repair Joint.assign Joint.compatible Joint.read_back Joint.merge Joint.separated Joint.wall_of_dep Joint.union_bound Joint.limit Joint.tight Joint.two_small Joint.cross > "$file"
sha256sum "$file"
python3 traceExport.py "$file"
bash nanoda.sh "$file"
