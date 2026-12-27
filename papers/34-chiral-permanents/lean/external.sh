#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
bash k_export
bash sk_export
sha256sum -c export-sha256.txt
python3 traceExport.py
lake check --paranoid --from-export .lake/complex-proof.ndjson
lake check --paranoid --from-export .lake/skew-proof.ndjson
