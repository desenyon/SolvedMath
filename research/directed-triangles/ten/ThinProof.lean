import ClauseProof

/-! Refutation of the thin case by kernel-checked applications. -/
open Lean Triangle.Strict.Tenth

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
run_cmd do
  let traceData ← IO.FS.readFile "thin.trace"
  Lean.Elab.Command.liftCoreM (Emit.construct true traceData)

namespace Triangle.Strict.Tenth

theorem thin_impossible (b : Thin) : False := ThinProof.empty b

end Triangle.Strict.Tenth
