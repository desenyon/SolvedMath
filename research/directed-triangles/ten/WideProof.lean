import ClauseProof

/-! Refutation of the wide case by kernel-checked applications. -/
open Lean Triangle.Strict.Tenth

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
run_cmd do
  let traceData ← IO.FS.readFile "wide.trace"
  Lean.Elab.Command.liftCoreM (Emit.construct false traceData)

namespace Triangle.Strict.Tenth

theorem wide_impossible (b : Wide) : False := WideProof.empty b

end Triangle.Strict.Tenth
