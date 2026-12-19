#!/usr/bin/env bash
# Supply the directed-triangles directory. A second optional argument is
# an existing directory of compiled extension modules for local checking.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
root=$(cd "${1:?Pass the directory containing directed-triangles/lakefile.toml}" && pwd)
cache=""
if [[ $# -gt 1 ]]; then cache=$(cd "$2" && pwd); fi
cd "$root"
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT
if [[ -z "$cache" ]]; then
    lake build Descent
    cp {weight,strict,bounds,sides,nine,ten,reach,cross,merge}/*.lean "$stage/"
fi
cp "$src"/*.lean "$stage/"
export LEAN_PATH="$stage${cache:+:$cache}:$(lake env printenv LEAN_PATH)"
export PATH="$(lake env printenv PATH)"
cd "$stage"
if [[ -z "$cache" ]]; then
    python3 -S - <<'PY' > order.txt
from pathlib import Path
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
visit('Touch')
visit('Low')
PY
    while read -r m; do
        [[ "$m" == Touch || "$m" == Low ]] || lean -o "$m.olean" "$m.lean"
    done < order.txt
fi
lean -o Touch.olean Touch.lean
lean -o Low.olean Low.lean
leanchecker -v Touch Low
