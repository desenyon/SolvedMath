import Ten
import Lean

#print Triangle.TriangleCase
#print Triangle.Strict.Nine.Board
#print Triangle.Strict.Nine.Board.arc
#print Triangle.Strict.Nine.Board.heavy
#print Triangle.Strict.Nine.Board.via
#print Triangle.Strict.Nine.Board.none9
#print Triangle.Strict.Nine.Board.except
#print Triangle.Strict.Nine.Proof.empty
#print Triangle.Strict.TenCase
#check Triangle.Strict.Nine.anchor
#print axioms Triangle.Strict.Nine.anchor
#check Triangle.Strict.Nine.Board.inj
#print axioms Triangle.Strict.Nine.Board.inj
#check Triangle.Strict.Nine.Board.path
#print axioms Triangle.Strict.Nine.Board.path
#check Triangle.Strict.Nine.Board.square
#print axioms Triangle.Strict.Nine.Board.square
#check Triangle.Strict.Nine.Board.up
#print axioms Triangle.Strict.Nine.Board.up
#check Triangle.Strict.Nine.Board.dn
#print axioms Triangle.Strict.Nine.Board.dn
#check Triangle.Strict.Nine.hits
#print axioms Triangle.Strict.Nine.hits
#check Triangle.Strict.Nine.Board.hit
#print axioms Triangle.Strict.Nine.Board.hit
#check Triangle.Strict.Nine.Board.cost
#print axioms Triangle.Strict.Nine.Board.cost
#check Triangle.Strict.Nine.Proof.empty
#print axioms Triangle.Strict.Nine.Proof.empty
#check Triangle.Strict.Nine.impossible
#print axioms Triangle.Strict.Nine.impossible
#check Triangle.Strict.Packed.ten
#print axioms Triangle.Strict.Packed.ten
#check Triangle.Strict.nine_infeasible
#print axioms Triangle.Strict.nine_infeasible
#check Triangle.Strict.nine_bound
#print axioms Triangle.Strict.nine_bound
#check Triangle.Strict.triangle_iff_ten
#print axioms Triangle.Strict.triangle_iff_ten

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let scope := #[`Anchor,`Geometry,`Pigeon,`Rules,`Emit,`Driver,`Refutation,`Ten]
  let mut names : Std.HashSet Name := {}
  let mut count := 0
  let mut generated := 0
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
          if Name.isPrefixOf `Triangle.Strict.Nine.Proof decl then
            generated := generated + 1
  unless names.size == scope.size do
    throwError m!"Unexpected audit scope: {names.size} modules"
  unless generated == 5251 do
    throwError m!"Incorrect proof count {generated}"
  logInfo m!"Checked {generated} generated clause proofs."
  logInfo m!"Passed {count} theorem declarations including helpers in {names.size} modules."
