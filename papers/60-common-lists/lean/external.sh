#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
file=.lake/full-closure.ndjson
lake env "$(lean --print-prefix)/bin/leanexport" Fidelity -- Paint.common Independent.protocol Independent.list_coloring Independent.resolution Paint.tangent Paint.limit Paint.upper Paint.ground Paint.blocked Paint.no_move Paint.transfer Paint.balance Paint.conserve Paint.gain Paint.live_move Paint.ordered Paint.compress Paint.policy Paint.progress Paint.finish > "$file"
sha256sum "$file"
python3 traceExport.py "$file"
bash nanoda.sh "$file"
