#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --check --quiet SHA256SUMS
bash build.sh | tee new-build.log
diff -u audit.txt result.txt
diff -u kernel-local.txt local.txt
diff -u kernel-fresh.txt fresh.txt
diff -u build.log new-build.log
python3 -S tests.py | diff -u tests.txt -
python3 -S checks.py | diff -u checks.txt -
python3 -S verify_switch.py | diff -u switch.txt -
python3 -S certificate_tests.py | diff -u certificates.txt -
python3 -S palette_tests.py | diff -u palette.txt -
echo 'The proof audit, kernel logs and arithmetic checks matched.'
