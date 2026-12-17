#!/usr/bin/env bash
# Replay the small independent computations with Python assertions enabled.
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export OPENBLAS_NUM_THREADS=1
for name in orientations palettes; do
    python3 "checks/$name.py" | diff -u "checks/$name.txt" -
    echo "Passed $name"
done
python3 ../papers/11-double-stars/checks/sanity.py | diff -u ../papers/11-double-stars/sanity.txt -
python3 ../papers/13-four-star/check.py | diff -u ../papers/13-four-star/verification.txt -
echo 'Passed double-star sanity checks and four-edge star computations'
