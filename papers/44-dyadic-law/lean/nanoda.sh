#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_ABORT_ON_PANIC=1
bin="$(lean --print-prefix)/bin/nanoda_bin"
exportfile="$(realpath "$1")"
cfg="$(mktemp .lake/nanoda-XXXXXX)"
trap 'rm -f "$cfg"' EXIT
python3 - "$exportfile" >"$cfg" <<'PY'
import json,sys
json.dump(dict(use_stdin=False,export_file_path=sys.argv[1],
               permitted_axioms=['propext','Classical.choice','Quot.sound'],
               unpermitted_axiom_hard_error=True,num_threads=4,
               nat_extension=True,string_extension=True),sys.stdout)
PY
echo 'Checking all exported declarations with nanoda'
bwrap --ro-bind /usr /usr --ro-bind /lib /lib --ro-bind /lib64 /lib64 \
      --proc /proc --dev /dev --tmpfs /tmp --unshare-all --die-with-parent \
      --ro-bind "$bin" /nanoda_bin --ro-bind "$exportfile" "$exportfile" \
      --ro-bind "$cfg" /cfg --chdir /tmp /nanoda_bin /cfg
echo 'nanoda accepted the export'
