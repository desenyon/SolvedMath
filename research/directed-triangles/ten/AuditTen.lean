import Eleven
import Lean

#print Triangle.TriangleCase
#print Triangle.Strict.Tenth.Board
#print Triangle.Strict.Tenth.Wide
#print Triangle.Strict.Tenth.Thin
#print Triangle.Strict.Tenth.Board.arc
#print Triangle.Strict.Tenth.Board.heavy
#print Triangle.Strict.Tenth.Board.via
#print Triangle.Strict.Tenth.Board.term
#print Triangle.Strict.Tenth.Board.good
#print Triangle.Strict.Tenth.Board.total
#print Triangle.Strict.Tenth.WideProof.empty
#print Triangle.Strict.Tenth.ThinProof.empty
#print Triangle.Strict.ElevenCase
#check Triangle.Strict.Tenth.sort4
#print axioms Triangle.Strict.Tenth.sort4
#check Triangle.Strict.Tenth.wide
#print axioms Triangle.Strict.Tenth.wide
#check Triangle.Strict.Tenth.thin
#print axioms Triangle.Strict.Tenth.thin
#check Triangle.Strict.Tenth.Board.bij
#print axioms Triangle.Strict.Tenth.Board.bij
#check Triangle.Strict.Tenth.Board.hit
#print axioms Triangle.Strict.Tenth.Board.hit
#check Triangle.Strict.Tenth.Board.cost
#print axioms Triangle.Strict.Tenth.Board.cost
#check Triangle.Strict.Tenth.Board.signed
#print axioms Triangle.Strict.Tenth.Board.signed
#check Triangle.Strict.Tenth.Board.row
#print axioms Triangle.Strict.Tenth.Board.row
#check Triangle.Strict.Tenth.Thin.up
#print axioms Triangle.Strict.Tenth.Thin.up
#check Triangle.Strict.Tenth.Wide.dn
#print axioms Triangle.Strict.Tenth.Wide.dn
#check Triangle.Strict.Tenth.WideProof.empty
#print axioms Triangle.Strict.Tenth.WideProof.empty
#check Triangle.Strict.Tenth.ThinProof.empty
#print axioms Triangle.Strict.Tenth.ThinProof.empty
#check Triangle.Strict.Tenth.wide_impossible
#print axioms Triangle.Strict.Tenth.wide_impossible
#check Triangle.Strict.Tenth.thin_impossible
#print axioms Triangle.Strict.Tenth.thin_impossible
#check Triangle.Strict.Packed.eleven
#print axioms Triangle.Strict.Packed.eleven
#check Triangle.Strict.ten_infeasible
#print axioms Triangle.Strict.ten_infeasible
#check Triangle.Strict.ten_bound
#print axioms Triangle.Strict.ten_bound
#check Triangle.Strict.triangle_iff_eleven
#print axioms Triangle.Strict.triangle_iff_eleven

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let scope := #[`SortFour,`Labels,`WideCase,`ThinCase,`TenGraph,`TenHits,`SignedRows,`Pins,`WitnessTerm,`ClauseRule,`ClauseProof,`WideProof,`ThinProof,`Eleven]
  let mut names : Std.HashSet Name := {}
  let mut count := 0
  let mut wide := 0
  let mut thin := 0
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
          if Name.isPrefixOf `Triangle.Strict.Tenth.WideProof decl then
            wide := wide + 1
          if Name.isPrefixOf `Triangle.Strict.Tenth.ThinProof decl then
            thin := thin + 1
  unless names.size == scope.size do
    throwError m!"Unexpected audit scope: {names.size} modules"
  unless wide == 8881 && thin == 4443 do
    throwError m!"Incorrect proof counts {wide} and {thin}"
  logInfo m!"Checked {wide} wide and {thin} thin generated declarations."
  logInfo m!"Passed {count} theorem declarations including helpers in {names.size} modules."
