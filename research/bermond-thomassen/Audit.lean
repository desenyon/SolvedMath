import Packing
import Lean

#print Packing.Free
#print Packing.IsTriangle
#print Packing.IsPacking
#print Packing.IsMaximalPacking
#check Packing.removal
#check Packing.exists_maximal_packing
#check Packing.maximal_packing_bound
#print axioms Packing.maximal_packing_bound

open Lean in
run_cmd do
  let env ← getEnv
  let mods : List Name := [`Missing, `Packing]
  let mut names : Std.HashSet Name := {}
  let mut count := 0
  for (decl, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? decl then
      let mod := env.header.moduleNames[idx.toNat]!
      if mods.contains mod then
        names := names.insert mod
        if ci matches .axiomInfo _ then
          throwError m!"Unexpected axiom {decl}"
        if ci matches .thmInfo _ then
          for ax in ← collectAxioms decl do
            unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
              throwError m!"{decl} depends on {ax}"
          count := count + 1
  unless names.size == mods.length && count > 0 do
    throwError m!"Unexpected scope {names.size} modules and {count} theorems"
  logInfo m!"Passed {count} theorem declarations including helpers in {names.size} modules."
