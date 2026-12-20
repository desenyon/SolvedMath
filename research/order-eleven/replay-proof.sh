#!/usr/bin/env bash
# From a checkout with the pinned toolchain and mathlib cache.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
cd "$src"
sha256sum --check --quiet SHA256SUMS
cd ../directed-triangles
sha256sum --check --quiet SHA256SUMS
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT
export LEAN_NUM_THREADS=2
lake build Descent
export LEAN_PATH="$stage:$(lake env printenv LEAN_PATH)"
export PATH="$(lake env printenv PATH)"
cp {weight,strict,bounds,sides,nine,ten,reach,cross,merge,side}/*.lean nine/*.trace ten/*.trace "$stage/"
cd "$stage"
general=(Positive DiscountTest StrictPrice ResponseCover WalkTest DeleteWalk Fractional)
cp "$src"/structural/*.lean .
targets=("${general[@]}")
case "${1:-}" in
    --structural) ;;
    '') targets+=(Successors Ten SixSide) ;;
    *) echo 'Usage: bash replay-proof.sh [--structural]' >&2; exit 2 ;;
esac

# Compile the earlier extensions in import order. Leave the new modules
# for the stricter compiler settings below.
python3 -B -S - "${targets[@]}" <<'PY' > prerequisite-order
from pathlib import Path
import sys
seen = set()
def visit(name):
    path = Path(name + '.lean')
    if name in seen or not path.exists():
        return
    seen.add(name)
    for line in path.read_text().splitlines():
        if line.startswith('import '):
            visit(line.split()[1])
    print(name)
for target in sys.argv[1:]:
    visit(target)
PY
while read -r m; do
    if [[ " ${general[*]} " != *" $m "* ]]; then
        lean -o "$m.olean" "$m.lean"
    fi
done < prerequisite-order
compile() {
    for m in "$@"; do
        echo "Compiling $m"
        lean -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean"
    done
}
compile "${general[@]}"
leanchecker -v "${general[@]}" > structural-local.txt 2>&1
diff -u "$src/structural/kernel-local.txt" structural-local.txt
lean -DwarningAsError=true GeneralAudit.lean > general-audit.txt
diff -u "$src/structural/audit.txt" general-audit.txt
if [[ "${1:-}" == --structural ]]; then exit 0; fi

formal="$src/formal"
cp "$formal"/*.lean .
python3 -B -S "$formal/certificate.py" --output instructions.txt
python3 -B -S "$formal/split.py" instructions.txt > plan
diff -u "$formal/blocks.txt" plan
base=(BoardEleven GraphEleven HitsEleven LabelMax Gates ScoresEleven WitnessEleven RulesEleven DeriveEleven)
mapfile -t blocks < <(awk '{print $1}' plan)
compile "${base[@]}" "${blocks[@]}" ProofEleven Twelve
export LEAN_NUM_THREADS=1
leanchecker -v "${base[@]}" > local.txt 2>&1
for m in "${blocks[@]}" ProofEleven Twelve; do
    leanchecker -v "$m" >> local.txt 2>&1
done
diff -u "$formal/kernel-local.txt" local.txt
lean -DwarningAsError=true OrderAudit.lean > audit.txt
diff -u "$formal/audit.txt" audit.txt
leanchecker -v --fresh Twelve > fresh.txt 2>&1
diff -u "$formal/kernel-fresh.txt" fresh.txt
tail -2 audit.txt
cat fresh.txt
