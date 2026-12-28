#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
file=.lake/full-closure.ndjson
lake env "$(lean --print-prefix)/bin/leanexport" Fidelity -- Block.uncovered Independent.circuit_paths Block.dim_span Block.aug Block.linear_iff Block.bound Block.many Block.base_of_indep Block.left Block.right Block.beats Block.save Block.overhead Block.small Block.ev Block.od Block.even_clear Block.room Block.nonneighbor Block.trials_clear Block.unique_addr Block.off Block.inject Block.sizeCode Block.coord Block.separated Block.fill_inj Block.recovers Block.encode Block.counting > "$file"
sha256sum "$file"
python3 traceExport.py "$file"
bash nanoda.sh "$file"
