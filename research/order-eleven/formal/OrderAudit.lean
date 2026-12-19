import Twelve
import Lean

#print Triangle.TriangleCase
#print Triangle.Strict.Packed
#print Triangle.Strict.FinalClass
#print Triangle.Strict.SideLimits
#print Triangle.Strict.TwelveCase
#print Triangle.Strict.Order11.Board
#print Triangle.Strict.Order11.Opt
#check Triangle.Strict.Order11.labelMax
#print axioms Triangle.Strict.Order11.labelMax
#check Triangle.Strict.Order11.impossible
#print axioms Triangle.Strict.Order11.impossible
#check Triangle.Strict.Packed.twelve
#print axioms Triangle.Strict.Packed.twelve
#check Triangle.Strict.eleven_infeasible
#print axioms Triangle.Strict.eleven_infeasible
#check Triangle.Strict.eleven_bound
#print axioms Triangle.Strict.eleven_bound
#check Triangle.Strict.triangle_iff_twelve
#print axioms Triangle.Strict.triangle_iff_twelve

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let scope := #[`BoardEleven, `GraphEleven, `HitsEleven, `LabelMax, `Gates, `ScoresEleven, `WitnessEleven, `RulesEleven, `DeriveEleven, `Initial00, `Initial01, `Initial02, `Initial03, `Initial04, `Initial05, `Initial06, `Initial07, `Initial08, `Initial09, `Chain00, `Chain01, `Chain02, `Chain03, `Chain04, `Chain05, `Chain06, `Chain07, `Chain08, `Chain09, `Chain10, `Chain11, `Chain12, `Chain13, `Chain14, `Chain15, `Chain16, `Chain17, `Chain18, `Chain19, `ProofEleven, `Twelve]
  let mut refuted := 0
  let mut signs := 0
  let mut names : Std.HashSet Name := {}
  let mut count := 0
  for (decl, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? decl then
      let mod := env.header.moduleNames[idx.toNat]!
      if scope.contains mod then
        names := names.insert mod
        if ci matches .axiomInfo _ then
          throwError m!"Unexpected axiom {decl}"
        if ci matches .thmInfo _ then
          if Name.isPrefixOf `Triangle.Strict.Order11.Refutation decl then refuted := refuted + 1
          if Name.isPrefixOf `Triangle.Strict.Order11.Signs decl then signs := signs + 1
          for ax in ← collectAxioms decl do
            unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
              throwError m!"{decl} depends on {ax}"
          count := count + 1
  unless names.size == scope.size do
    throwError m!"Unexpected audit scope: {names.size} modules"
  logInfo m!"Passed {count} theorem declarations including helpers in {names.size} modules."
  unless refuted == 206879 && signs == 319 do
    throwError m!"Unexpected counts {refuted} and {signs}"
  logInfo m!"Checked {refuted} clauses and {signs} signed witnesses."
