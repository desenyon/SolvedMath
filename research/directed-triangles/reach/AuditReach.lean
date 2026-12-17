import CutWeight
import Lean

#print Triangle.Strict.wave
#print Triangle.Strict.deficit
#print Triangle.Strict.toll
#check Triangle.Strict.Levels.step_bound
#print axioms Triangle.Strict.Levels.step_bound
#check Triangle.Strict.Levels.wave_bound
#print axioms Triangle.Strict.Levels.wave_bound
#check Triangle.Strict.Levels.load
#print axioms Triangle.Strict.Levels.load
#check Triangle.Strict.Levels.separator
#print axioms Triangle.Strict.Levels.separator
#check Triangle.Strict.Levels.two_waves
#print axioms Triangle.Strict.Levels.two_waves
#check Triangle.Strict.Levels.cut_weight
#print axioms Triangle.Strict.Levels.cut_weight
open Lean in
run_cmd do
  let env ← getEnv
  let scope := #[`Reach,`Separator,`CutWeight]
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
          for ax in ← collectAxioms decl do
            unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
              throwError m!"{decl} depends on {ax}"
          count := count + 1
  unless names.size == scope.size do
    throwError m!"Unexpected audit scope: {names.size} modules"
  logInfo m!"Passed {count} theorem declarations including helpers in {names.size} modules."
