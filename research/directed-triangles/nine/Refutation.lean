import Driver

/-! Every row of the trace elaborates to a Lean expression. The
last derived theorem has an empty conclusion clause. -/
open Lean Triangle.Strict.Nine

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
run_cmd do
  let traceData ← IO.FS.readFile "nine.trace"
  Lean.Elab.Command.liftCoreM (Emit.construct traceData)

namespace Triangle.Strict.Nine

theorem impossible (b : Board) : False := Proof.empty b

end Triangle.Strict.Nine
