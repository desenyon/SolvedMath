import FinalForm
import Lean

#print Triangle.TriangleCase
#print Triangle.Strict.coeff
#print Triangle.Strict.evalRow
#print Triangle.Strict.Feasible
#print Triangle.Strict.Reflects
#print Triangle.Strict.WeightedCase
#print Triangle.Strict.Copies
#print Triangle.Strict.Step
#print Triangle.Strict.copiesRel
#print Triangle.Strict.Example
#print Triangle.Strict.Least
#print Triangle.Strict.Packed
#print Triangle.Strict.Response
#print Triangle.Strict.Levels
#print Triangle.Strict.rise
#print Triangle.Strict.dist
#print Triangle.Strict.price
#print Triangle.Strict.discount
#print Triangle.Strict.Separated
#print Triangle.Strict.Candidate
#print Triangle.Strict.FinalClass
#print Triangle.Strict.FinalCase
#check Triangle.Strict.copies_oriented
#print axioms Triangle.Strict.copies_oriented
#check Triangle.Strict.copies_free
#print axioms Triangle.Strict.copies_free
#check Triangle.Strict.copies_count
#print axioms Triangle.Strict.copies_count
#check Triangle.Strict.realize
#print axioms Triangle.Strict.realize
#check Triangle.Strict.triangle_iff_weighted
#print axioms Triangle.Strict.triangle_iff_weighted
#check Triangle.Strict.choose_packed
#print axioms Triangle.Strict.choose_packed
#check Triangle.Strict.Least.proper
#print axioms Triangle.Strict.Least.proper
#check Triangle.Strict.Least.reflects
#print axioms Triangle.Strict.Least.reflects
#check Triangle.Strict.vanish
#print axioms Triangle.Strict.vanish
#check Triangle.Strict.Reflects.response
#print axioms Triangle.Strict.Reflects.response
#check Triangle.Strict.Reflects.reverse
#print axioms Triangle.Strict.Reflects.reverse
#check Triangle.Strict.Reflects.levels
#print axioms Triangle.Strict.Reflects.levels
#check Triangle.Strict.Reflects.private_in
#print axioms Triangle.Strict.Reflects.private_in
#check Triangle.Strict.Packed.paths
#print axioms Triangle.Strict.Packed.paths
#check Triangle.Strict.triple_score
#print axioms Triangle.Strict.triple_score
#check Triangle.Strict.Levels.difference
#print axioms Triangle.Strict.Levels.difference
#check Triangle.Strict.discount_out
#print axioms Triangle.Strict.discount_out
#check Triangle.Strict.discount_witness
#print axioms Triangle.Strict.discount_witness
#check Triangle.Strict.Levels.local_bound
#print axioms Triangle.Strict.Levels.local_bound
#check Triangle.Strict.Levels.separated
#print axioms Triangle.Strict.Levels.separated
#check Triangle.Strict.Least.prime
#print axioms Triangle.Strict.Least.prime
#check Triangle.Strict.Packed.forks
#print axioms Triangle.Strict.Packed.forks
#check Triangle.Strict.Packed.candidate
#print axioms Triangle.Strict.Packed.candidate
#check Triangle.Strict.triangle_iff_reduced
#print axioms Triangle.Strict.triangle_iff_reduced
#check Triangle.Strict.mantel
#print axioms Triangle.Strict.mantel
#check Triangle.Strict.disjoint_estimate
#print axioms Triangle.Strict.disjoint_estimate
#check Triangle.Strict.shortcut
#print axioms Triangle.Strict.shortcut
#check Triangle.Strict.Reflects.shared
#print axioms Triangle.Strict.Reflects.shared
#check Triangle.Strict.Shape.patterns
#print axioms Triangle.Strict.Shape.patterns
#check Triangle.Strict.Shape.irregular
#print axioms Triangle.Strict.Shape.irregular
#check Triangle.Strict.Shape.eight
#print axioms Triangle.Strict.Shape.eight
#check Triangle.Strict.Packed.finalClass
#print axioms Triangle.Strict.Packed.finalClass
#check Triangle.Strict.triangle_iff_final
#print axioms Triangle.Strict.triangle_iff_final
#check Triangle.Strict.small_infeasible
#print axioms Triangle.Strict.small_infeasible

open Lean in
run_cmd do
  let env ← getEnv
  let scope := #[`Threshold,`Circle,`Realize,`Least,`Response,`Levels,`Paths,`Contrast,`Discount,`Separation,`Indivisible,`Forks,`Reduction,`Density,`Shortcut,`Three,`Classify,`Small,`Size,`FinalForm]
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
