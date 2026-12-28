#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir clean
mkdir clean/.lake
ln -s "$(realpath .lake/packages)" clean/.lake/packages
cp -r R F *.lean lakefile.toml lake-manifest.json lean-toolchain external.sh nanoda.sh traceExport.py clean/
cd clean
lake build Fidelity > build.log 2>&1
if [ -n "${SCRATCH_DIR:-}" ]; then
  ln -s "$(mktemp -p "$SCRATCH_DIR")" .lake/full-closure.ndjson
fi
bash external.sh
cmp .lake/full-closure.ndjson ../.lake/full-closure.ndjson
echo "Fresh build and comparison passed"
