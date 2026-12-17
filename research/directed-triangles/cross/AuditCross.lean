import Combined
import Lean

#print Triangle.TriangleCase
#print Triangle.Strict.Single
#print Triangle.Strict.surplus
#print Triangle.Strict.approaching
#print Triangle.Strict.sourcesAt
#print Triangle.Strict.remainingAt
#print Triangle.Strict.withinIn
#print Triangle.Strict.joined
#print Triangle.Strict.elsewhere
#print Triangle.Strict.charge
#print Triangle.Strict.Tip
#print Triangle.Strict.SplitCycle
#print Triangle.Strict.CrossLimits
#print Triangle.Strict.CrossCase
#check Triangle.Strict.Levels.back_step
#print axioms Triangle.Strict.Levels.back_step
#check Triangle.Strict.Levels.back_wave
#print axioms Triangle.Strict.Levels.back_wave
#check Triangle.Strict.Single.depth
#print axioms Triangle.Strict.Single.depth
#check Triangle.Strict.Single.all_targets
#print axioms Triangle.Strict.Single.all_targets
#check Triangle.Strict.Single.reaches
#print axioms Triangle.Strict.Single.reaches
#check Triangle.Strict.Single.subset_bound
#print axioms Triangle.Strict.Single.subset_bound
#check Triangle.Strict.missed_twice_sum
#print axioms Triangle.Strict.missed_twice_sum
#check Triangle.Strict.Single.touched
#print axioms Triangle.Strict.Single.touched
#check Triangle.Strict.Single.miss_lower
#print axioms Triangle.Strict.Single.miss_lower
#check Triangle.Strict.Single.internal
#print axioms Triangle.Strict.Single.internal
#check Triangle.Strict.Single.more_edges
#print axioms Triangle.Strict.Single.more_edges
#check Triangle.Strict.Single.fork
#print axioms Triangle.Strict.Single.fork
#check Triangle.Strict.Single.reverse_fork
#print axioms Triangle.Strict.Single.reverse_fork
#check Triangle.Strict.Single.charged
#print axioms Triangle.Strict.Single.charged
#check Triangle.Strict.Single.tip
#print axioms Triangle.Strict.Single.tip
#check Triangle.Strict.Tip.budget
#print axioms Triangle.Strict.Tip.budget
#check Triangle.Strict.bill_le
#print axioms Triangle.Strict.bill_le
#check Triangle.Strict.Tip.aggregate
#print axioms Triangle.Strict.Tip.aggregate
#check Triangle.Strict.Tip.extra
#print axioms Triangle.Strict.Tip.extra
#check Triangle.Strict.Tip.no_extra
#print axioms Triangle.Strict.Tip.no_extra
#check Triangle.Strict.Single.five_out
#print axioms Triangle.Strict.Single.five_out
#check Triangle.Strict.Single.five_in
#print axioms Triangle.Strict.Single.five_in
#check Triangle.Strict.Single.twelve
#print axioms Triangle.Strict.Single.twelve
#check Triangle.Strict.Single.bypass
#print axioms Triangle.Strict.Single.bypass
#check Triangle.Strict.Single.prune
#print axioms Triangle.Strict.Single.prune
#check Triangle.Strict.SplitCycle.equations
#print axioms Triangle.Strict.SplitCycle.equations
#check Triangle.Strict.split_cost
#print axioms Triangle.Strict.split_cost
#check Triangle.Strict.SplitCycle.total
#print axioms Triangle.Strict.SplitCycle.total
#check Triangle.Strict.Single.no_split
#print axioms Triangle.Strict.Single.no_split
#check Triangle.Strict.Packed.through_eleven
#print axioms Triangle.Strict.Packed.through_eleven
#check Triangle.Strict.Packed.cross_limits
#print axioms Triangle.Strict.Packed.cross_limits
#check Triangle.Strict.triangle_iff_cross
#print axioms Triangle.Strict.triangle_iff_cross

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let scope := #[`Backward,`Targets,`Depth,`TwoSteps,`Missed,`Footprint,`Internal,`JointSets,`FourTip,`TipBudget,`Incidence,`ExcludeTip,`Pruning,`SplitCycle,`SplitCost,`ExcludeSplit,`CrossLimits,`Combined]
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
