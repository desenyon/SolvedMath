import Frontier
import Lean

#print Triangle.TriangleCase
#print Triangle.Strict.weight
#print Triangle.Strict.excessL
#print Triangle.Strict.lossU
#print Triangle.Strict.absent
#print Triangle.Strict.uncovered
#print Triangle.Strict.Guards
#print Triangle.Strict.localOut
#print Triangle.Strict.sinks
#print Triangle.Strict.Escape
#print Triangle.Strict.Outside
#print Triangle.Strict.Branches
#print Triangle.Strict.Frame
#print Triangle.Strict.Limits
#print Triangle.Strict.LimitedCase
#check Triangle.Strict.Single.split
#print axioms Triangle.Strict.Single.split
#check Triangle.Strict.Single.sides
#print axioms Triangle.Strict.Single.sides
#check Triangle.Strict.Single.arithmetic
#print axioms Triangle.Strict.Single.arithmetic
#check Triangle.Strict.Single.hit
#print axioms Triangle.Strict.Single.hit
#check Triangle.Strict.weight_union
#print axioms Triangle.Strict.weight_union
#check Triangle.Strict.uncovered_le
#print axioms Triangle.Strict.uncovered_le
#check Triangle.Strict.Single.guard_cost
#print axioms Triangle.Strict.Single.guard_cost
#check Triangle.Strict.Single.balance
#print axioms Triangle.Strict.Single.balance
#check Triangle.Strict.Single.outflow
#print axioms Triangle.Strict.Single.outflow
#check Triangle.Strict.Single.unguarded
#print axioms Triangle.Strict.Single.unguarded
#check Triangle.Strict.Single.escape
#print axioms Triangle.Strict.Single.escape
#check Triangle.Strict.Escape.triple
#print axioms Triangle.Strict.Escape.triple
#check Triangle.Strict.weight_diff
#print axioms Triangle.Strict.weight_diff
#check Triangle.Strict.weight_mono
#print axioms Triangle.Strict.weight_mono
#check Triangle.Strict.Single.layers
#print axioms Triangle.Strict.Single.layers
#check Triangle.Strict.Single.two_layers
#print axioms Triangle.Strict.Single.two_layers
#check Triangle.Strict.Single.only_cost
#print axioms Triangle.Strict.Single.only_cost
#check Triangle.Strict.Single.sink_budget
#print axioms Triangle.Strict.Single.sink_budget
#check Triangle.Strict.Single.no_unique
#print axioms Triangle.Strict.Single.no_unique
#check Triangle.Strict.Single.four_out
#print axioms Triangle.Strict.Single.four_out
#check Triangle.Strict.Single.four_in
#print axioms Triangle.Strict.Single.four_in
#check Triangle.Strict.Single.ten
#print axioms Triangle.Strict.Single.ten
#check Triangle.Strict.Packed.branches
#print axioms Triangle.Strict.Packed.branches
#check Triangle.Strict.Packed.two_out
#print axioms Triangle.Strict.Packed.two_out
#check Triangle.Strict.Packed.three_out
#print axioms Triangle.Strict.Packed.three_out
#check Triangle.Strict.Packed.frame
#print axioms Triangle.Strict.Packed.frame
#check Triangle.Strict.Frame.sink
#print axioms Triangle.Strict.Frame.sink
#check Triangle.Strict.cover_two
#print axioms Triangle.Strict.cover_two
#check Triangle.Strict.cover_three
#print axioms Triangle.Strict.cover_three
#check Triangle.Strict.Frame.uniform
#print axioms Triangle.Strict.Frame.uniform
#check Triangle.Strict.Frame.noReturn
#print axioms Triangle.Strict.Frame.noReturn
#check Triangle.Strict.Frame.via_out
#print axioms Triangle.Strict.Frame.via_out
#check Triangle.Strict.Frame.ordered
#print axioms Triangle.Strict.Frame.ordered
#check Triangle.Strict.Frame.sends_both
#print axioms Triangle.Strict.Frame.sends_both
#check Triangle.Strict.Frame.witnesses
#print axioms Triangle.Strict.Frame.witnesses
#check Triangle.Strict.Frame.clash
#print axioms Triangle.Strict.Frame.clash
#check Triangle.Strict.Frame.impossible
#print axioms Triangle.Strict.Frame.impossible
#check Triangle.Strict.Packed.nine
#print axioms Triangle.Strict.Packed.nine
#check Triangle.Strict.eight_infeasible
#print axioms Triangle.Strict.eight_infeasible
#check Triangle.Strict.Levels.sharper
#print axioms Triangle.Strict.Levels.sharper
#check Triangle.Strict.Packed.limits
#print axioms Triangle.Strict.Packed.limits
#check Triangle.Strict.triangle_iff_limited
#print axioms Triangle.Strict.triangle_iff_limited

open Lean in
run_cmd do
  let env ← getEnv
  let scope := #[`Sides,`CoverCost,`SinkCost,`Escape,`TwoLayers,`ManyTargets,`FourAside,`EightFrame,`Return,`Order,`Nine,`Frontier]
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
