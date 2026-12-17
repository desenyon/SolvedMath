import Narrow
import Lean

#print Triangle.TriangleCase
#print Triangle.Strict.Levels
#print Triangle.Strict.Admissible
#print Triangle.Strict.PriceCap
#print Triangle.Strict.Single
#print Triangle.Strict.Residual
#print Triangle.Strict.Restrictions
#print Triangle.Strict.NarrowCase
#check Triangle.Strict.Least.weak_proper
#print axioms Triangle.Strict.Least.weak_proper
#check Triangle.Strict.Least.boundary
#print axioms Triangle.Strict.Least.boundary
#check Triangle.Strict.Least.local_expansion
#print axioms Triangle.Strict.Least.local_expansion
#check Triangle.Strict.Least.incoming_bound
#print axioms Triangle.Strict.Least.incoming_bound
#check Triangle.Strict.Least.moment
#print axioms Triangle.Strict.Least.moment
#check Triangle.Strict.Levels.concentration
#print axioms Triangle.Strict.Levels.concentration
#check Triangle.Strict.joint_witness
#print axioms Triangle.Strict.joint_witness
#check Triangle.Strict.Admissible.term
#print axioms Triangle.Strict.Admissible.term
#check Triangle.Strict.Levels.joint
#print axioms Triangle.Strict.Levels.joint
#check Triangle.Strict.Admissible.rescale
#print axioms Triangle.Strict.Admissible.rescale
#check Triangle.Strict.Levels.budget
#print axioms Triangle.Strict.Levels.budget
#check Triangle.Strict.Reflects.half
#print axioms Triangle.Strict.Reflects.half
#check Triangle.Strict.Least.reverse
#print axioms Triangle.Strict.Least.reverse
#check Triangle.Strict.Least.private_out
#print axioms Triangle.Strict.Least.private_out
#check Triangle.Strict.Least.private_before
#print axioms Triangle.Strict.Least.private_before
#check Triangle.Strict.Levels.neutral_mass
#print axioms Triangle.Strict.Levels.neutral_mass
#check Triangle.Strict.Least.singleton_pair
#print axioms Triangle.Strict.Least.singleton_pair
#check Triangle.Strict.Least.two_neutrals
#print axioms Triangle.Strict.Least.two_neutrals
#check Triangle.Strict.PriceCap.allowed
#print axioms Triangle.Strict.PriceCap.allowed
#check Triangle.Strict.Levels.cap_gap
#print axioms Triangle.Strict.Levels.cap_gap
#check Triangle.Strict.Least.order_cap
#print axioms Triangle.Strict.Least.order_cap
#check Triangle.Strict.Levels.order_gap
#print axioms Triangle.Strict.Levels.order_gap
#check Triangle.Strict.Single.edge
#print axioms Triangle.Strict.Single.edge
#check Triangle.Strict.Packed.reverse
#print axioms Triangle.Strict.Packed.reverse
#check Triangle.Strict.Single.targets
#print axioms Triangle.Strict.Single.targets
#check Triangle.Strict.Single.flip
#print axioms Triangle.Strict.Single.flip
#check Triangle.Strict.Single.not_single
#print axioms Triangle.Strict.Single.not_single
#check Triangle.Strict.Reflects.four
#print axioms Triangle.Strict.Reflects.four
#check Triangle.Strict.Packed.unique_single
#print axioms Triangle.Strict.Packed.unique_single
#check Triangle.Strict.Single.residual
#print axioms Triangle.Strict.Single.residual
#check Triangle.Strict.Single.out_sum
#print axioms Triangle.Strict.Single.out_sum
#check Triangle.Strict.Single.lower
#print axioms Triangle.Strict.Single.lower
#check Triangle.Strict.Single.interval
#print axioms Triangle.Strict.Single.interval
#check Triangle.Strict.Single.rise
#print axioms Triangle.Strict.Single.rise
#check Triangle.Strict.Packed.restrictions
#print axioms Triangle.Strict.Packed.restrictions
#check Triangle.Strict.triangle_iff_narrow
#print axioms Triangle.Strict.triangle_iff_narrow

open Lean in
run_cmd do
  let env ← getEnv
  let scope := #[`Boundary,`Concentration,`Joint,`Budget,`Neutrals,`Gap,`Single,`FourSet,`Residual,`PairWeights,`Narrow]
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
