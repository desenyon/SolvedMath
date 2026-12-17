#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
bash check.sh
lake env leanchecker -v Descent Local Seven Tiers Adjacent Independent ExceptionCase Triangle OAI.Combinatorics.SecondNeighborhood
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp weight/*.lean strict/*.lean bounds/*.lean sides/*.lean nine/*.lean nine/nine.trace ten/*.lean ten/*.trace ten/verify.sh reach/*.lean reach/verifyreach.sh cross/*.lean cross/verifycross.sh merge/*.lean merge/verifymerge.sh side/*.lean side/verifyside.sh "$tmp/"
bash "$tmp/verify.sh"
bash "$tmp/verifyreach.sh"
bash "$tmp/verifycross.sh"
bash "$tmp/verifymerge.sh"
bash "$tmp/verifyside.sh"
diff -u side/proof-audit.txt "$tmp/side-audit.txt"
diff -u merge/proof-audit.txt "$tmp/merge-audit.txt"
diff -u cross/proof-audit.txt "$tmp/cross-audit.txt"
diff -u reach/proof-audit.txt "$tmp/reach-audit.txt"
diff -u weight/proof-audit.txt "$tmp/previous-audit.txt"
diff -u strict/proof-audit.txt "$tmp/strict-audit.txt"
diff -u bounds/proof-audit.txt "$tmp/bounds-audit.txt"
diff -u sides/proof-audit.txt "$tmp/sides-audit.txt"
diff -u nine/proof-audit.txt "$tmp/nine-audit.txt"
diff -u ten/proof-audit.txt "$tmp/proof-audit.txt"
python3 weight/stress.py | diff -u weight/stress.txt -
python3 strict/examples.py | diff -u strict/examples.txt -
python3 bounds/diagnostics.py | diff -u bounds/diagnostics.txt -
python3 sides/checksides.py | diff -u sides/checksides.txt -
python3 nine/inspect_trace.py | diff -u nine/inspection.txt -
python3 ten/inspect_trace.py | diff -u ten/inspection.txt -
python3 reach/check_cuts.py | diff -u reach/cuts.txt -
python3 cross/check_cross.py | diff -u cross/checks.txt -
python3 cross/check_split.py | diff -u cross/split.txt -
python3 merge/check_merge.py | diff -u merge/checks.txt -
python3 -S side/verify.py | diff -u side/verify.log -
python3 -S side/recreate.py | diff -u side/recreate.log -
echo 'All ten extension audits and the exact diagnostics matched.'
