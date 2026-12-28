#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if grep -Enw 'sorry|admit|axiom|native_decide|unsafe|sorryAx|implemented_by|extern|opaque|run_tac|ofReduceBool|ofReduceNat|lcProof|trustCompiler|Lean.trustCompiler' Rainbow.lean Audit.lean Fidelity.lean N/*.lean N/Cert/*.lean; then
  echo "Disallowed proof shortcut in the library" >&2
  exit 1
fi
LEAN_NUM_THREADS=3 lake build Fidelity
lake env lean Audit.lean
lake env lean Fidelity.lean
lake env bash local-replay.sh
