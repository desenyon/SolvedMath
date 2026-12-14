#!/usr/bin/env bash
# Run from any directory. Override GENG or CXX if needed.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 local.py
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra verify.cpp -o "$tmp/verify"
: > "$tmp/out"
for n in {1..14}; do
    cap=4
    if ((n>=12)); then cap=3; fi
    "${GENG:-geng}" -qD"$cap" "$n" | "$tmp/verify" | tee -a "$tmp/out"
done
# The last field is an example maximizer and can vary by labeling or order.
diff -u <(cut -d' ' -f1-6 expected.txt) <(cut -d' ' -f1-6 "$tmp/out")
echo 'All graph counts match.'
