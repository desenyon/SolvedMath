import ExponentialBound
import Lean

/- Audit the entire solution module, including any private and generated helpers. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut count := 0
  let some idx := env.getModuleIdx? `ExponentialBound
    | throwError "Missing solution module."
  let data := env.header.moduleData[idx.toNat]!
  for decl in data.constNames, ci in data.constants do
    if ci matches .thmInfo _ then
      for ax in ← collectAxioms decl do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError m!"{decl} depends on {ax}"
      count := count + 1
  if count < 9 then
    throwError m!"Expected at least nine solution declarations. Found {count}."
  logInfo m!"Passed axiom audit for {count} theorem declarations including helpers."
#print axioms SolvedMath.Eigenvalues.Calculus.tangent_log_two
#print axioms SolvedMath.Eigenvalues.Calculus.log_ratio_derivative
#print axioms SolvedMath.Eigenvalues.Calculus.log_ratio_slope_pos
#print axioms SolvedMath.Eigenvalues.Calculus.ratio_strictMono
#print axioms SolvedMath.Eigenvalues.Calculus.rational_bound
#print axioms SolvedMath.Eigenvalues.Calculus.real_tail
#print axioms SolvedMath.Eigenvalues.Calculus.ordinary_bound
#print axioms SolvedMath.Eigenvalues.Calculus.exceptional_bounds
#print axioms SolvedMath.Eigenvalues.Calculus.exponential_bound
