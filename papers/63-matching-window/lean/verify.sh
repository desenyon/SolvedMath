#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if grep -Enw 'sorry|admit|axiom|native_decide|unsafe|sorryAx|implemented_by|extern|opaque|run_tac|ofReduceBool|ofReduceNat|lcProof|trustCompiler|Lean.trustCompiler' Mixture.lean Audit.lean Fidelity.lean E/*.lean P/*.lean; then
  echo "Disallowed proof shortcut in the library" >&2
  exit 1
fi
lake build Fidelity
lake env lean Audit.lean
lake env lean Fidelity.lean
lake env bash local-replay.sh
