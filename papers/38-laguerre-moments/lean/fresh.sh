#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir clean
mkdir clean/.lake
ln -s "$(realpath .lake/packages)" clean/.lake/packages
cp -r L Laguerre.lean lakefile.toml lake-manifest.json lean-toolchain build.sh second.sh clean/
cd clean
bash build.sh > build.log 2>&1
bash second.sh >> build.log 2>&1
sha256sum .lake/second.ndjson
cmp .lake/second.ndjson ../.lake/full-closure.ndjson
echo "Fresh build and comparison passed"
