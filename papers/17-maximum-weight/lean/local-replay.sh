#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
leanchecker --verbose Weight
leanchecker --verbose Extreme
