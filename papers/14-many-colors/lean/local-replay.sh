#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for name in Many/*.lean; do
  mod=${name%.lean}
  leanchecker --verbose "${mod//\//.}"
done
