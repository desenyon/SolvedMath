#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
stdbuf -oL leanchecker --verbose Fidelity SparsePermanent E
