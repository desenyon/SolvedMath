#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
if grep -Enw 'sorry|admit|axiom|native_decide|unsafe|sorryAx|implemented_by|extern|opaque|run_tac|ofReduceBool|ofReduceNat|lcProof|trustCompiler|Lean.trustCompiler' Chiral.lean Audit.lean SkAudit.lean C/*.lean K/*.lean; then
  echo "Disallowed proof shortcut in the library" >&2
  exit 1
fi
lake build Chiral
lake env lean Audit.lean
lake env leanchecker --verbose Chiral K
for ((i=0;i<34;i++)); do
  printf -v a %02d "$i"
  lake build C.Run"$a"
done
lake build C.Skew
lake env lean SkAudit.lean
lake env leanchecker --verbose C
