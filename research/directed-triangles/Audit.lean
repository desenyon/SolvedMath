import Descent
import Lean

#print OAI.SeymourSecondNeighborhood.IsOriented
#print OAI.SeymourSecondNeighborhood.firstNeighbors
#print Triangle.HasTriangle
#print Triangle.incoming
#print Triangle.neutral
#print Triangle.entry
#print Triangle.Balanced
#print Triangle.Charges
#print Triangle.TriangleCase
#print Triangle.Low
#print Triangle.margin
#print Triangle.Attains
#print Triangle.Residual
#print Triangle.HasShortcut
#print Triangle.critical
#print Triangle.TightCore
#print Triangle.Remaining
#print Triangle.Squares
#print Triangle.Restrictions
#check OAI.SeymourSecondNeighborhood.exists_goodVertex
#check Triangle.projected
#print axioms Triangle.projected
#check Triangle.arc_bound
#print axioms Triangle.arc_bound
#check Triangle.ordinary
#print axioms Triangle.ordinary
#check Triangle.target
#print axioms Triangle.target
#check Triangle.common_pair
#print axioms Triangle.common_pair
#check Triangle.triangle_shared_pair
#print axioms Triangle.triangle_shared_pair
#check Triangle.residual
#print axioms Triangle.residual
#check Triangle.Residual.enters
#print axioms Triangle.Residual.enters
#check Triangle.Residual.outside
#print axioms Triangle.Residual.outside
#check Triangle.NoShortcuts.path
#print axioms Triangle.NoShortcuts.path
#check Triangle.NoShortcuts.cycle
#print axioms Triangle.NoShortcuts.cycle
#check Triangle.cycle_contradiction
#print axioms Triangle.cycle_contradiction
#check Triangle.residual_core
#print axioms Triangle.residual_core
#check Triangle.six_of_shortcut
#print axioms Triangle.six_of_shortcut
#check Triangle.Residual.uncovered
#print axioms Triangle.Residual.uncovered
#check Triangle.Residual.two_misses
#print axioms Triangle.Residual.two_misses
#check Triangle.Remaining.retains
#print axioms Triangle.Remaining.retains
#check Triangle.Residual.reaches
#print axioms Triangle.Residual.reaches
#check Triangle.Residual.squares
#print axioms Triangle.Residual.squares
#check Triangle.seven_of_squares
#print axioms Triangle.seven_of_squares
#check Triangle.seven_remaining
#print axioms Triangle.seven_remaining
#check Triangle.seven_critical
#print axioms Triangle.seven_critical
#check Triangle.triangle_of_six_exceptions
#print axioms Triangle.triangle_of_six_exceptions
#check Triangle.triangle_of_no_shortcut
#print axioms Triangle.triangle_of_no_shortcut

#print Triangle.closedIn
#print Triangle.SquareCore
#print Triangle.Names
#print Triangle.Patterns
#print Triangle.Circulant
#check Triangle.common_closed
#print axioms Triangle.common_closed
#check Triangle.closed_only
#print axioms Triangle.closed_only
#check Triangle.no_chain
#print axioms Triangle.no_chain
#check Triangle.SquareCore.sole
#print axioms Triangle.SquareCore.sole
#check Triangle.SquareCore.branch
#print axioms Triangle.SquareCore.branch
#check Triangle.SquareCore.patterns
#print axioms Triangle.SquareCore.patterns
#check Triangle.SquareCore.irregular
#print axioms Triangle.SquareCore.irregular
#check Triangle.SquareCore.nested
#print axioms Triangle.SquareCore.nested
#check Triangle.full_columns
#print axioms Triangle.full_columns
#check Triangle.Circulant.equal
#print axioms Triangle.Circulant.equal
#check Triangle.Circulant.separated
#print axioms Triangle.Circulant.separated
#check Triangle.Circulant.interval
#print axioms Triangle.Circulant.interval
#check Triangle.Circulant.sum_bound
#print axioms Triangle.Circulant.sum_bound
#check Triangle.Circulant.impossible
#print axioms Triangle.Circulant.impossible
#check Triangle.SquareCore.exclude
#print axioms Triangle.SquareCore.exclude
#check Triangle.SquareCore.eight
#print axioms Triangle.SquareCore.eight
#check Triangle.eight_remaining
#print axioms Triangle.eight_remaining
#check Triangle.eight_critical
#print axioms Triangle.eight_critical
#check Triangle.triangle_of_seven_critical
#print axioms Triangle.triangle_of_seven_critical
#check Triangle.triangle_of_seven_exceptions
#print axioms Triangle.triangle_of_seven_exceptions

#print Triangle.CompleteOn
#print Triangle.LocalTournament
#print Triangle.First
#print Triangle.SquarePaths
#print Triangle.EvenColumns
#print Triangle.MinimalWalk
#print Triangle.OutTournaments
#print Triangle.Wheel
#print Triangle.part
#print Triangle.ActiveCore
#print Triangle.Projection
#print Triangle.Bundle
#print Triangle.Loads
#print Triangle.Slot
#print Triangle.Dense
#print Triangle.Smaller
#print Triangle.Homogeneous
#print Triangle.PrimeSet
#print Triangle.Collapse
#print Triangle.Skeleton
#print Triangle.Obstruction
#print Triangle.boundaryRows
#print Triangle.PrimePattern
#print Triangle.Alternatives
#print Triangle.Frontier
#print Triangle.FrontierCase
#check Triangle.CompleteOn.source
#print axioms Triangle.CompleteOn.source
#check Triangle.minimal_walk
#print axioms Triangle.minimal_walk
#check Triangle.MinimalWalk.predecessor
#print axioms Triangle.MinimalWalk.predecessor
#check Triangle.SquarePaths.no_trap
#print axioms Triangle.SquarePaths.no_trap
#check Triangle.SquarePaths.no_sinkless
#print axioms Triangle.SquarePaths.no_sinkless
#check Triangle.SquarePaths.before
#print axioms Triangle.SquarePaths.before
#check Triangle.SquarePaths.after
#print axioms Triangle.SquarePaths.after
#check Triangle.Wheel.advance
#print axioms Triangle.Wheel.advance
#check Triangle.Wheel.constant
#print axioms Triangle.Wheel.constant
#check Triangle.Wheel.out_eq
#print axioms Triangle.Wheel.out_eq
#check Triangle.count_arcs
#print axioms Triangle.count_arcs
#check Triangle.Wheel.regular
#print axioms Triangle.Wheel.regular
#check Triangle.Wheel.first_shift
#print axioms Triangle.Wheel.first_shift
#check Triangle.Wheel.second_shift
#print axioms Triangle.Wheel.second_shift
#check Triangle.Wheel.order
#print axioms Triangle.Wheel.order
#check Triangle.Wheel.same_weight
#print axioms Triangle.Wheel.same_weight
#check Triangle.Wheel.uniform
#print axioms Triangle.Wheel.uniform
#check Triangle.relative_dependence
#print axioms Triangle.relative_dependence
#check Triangle.lift_zero
#print axioms Triangle.lift_zero
#check Triangle.PositiveSum.enlarge
#print axioms Triangle.PositiveSum.enlarge
#check Triangle.Balanced.positive
#print axioms Triangle.Balanced.positive
#check Triangle.Projection.internal_columns
#print axioms Triangle.Projection.internal_columns
#check Triangle.Projection.nonnegative
#print axioms Triangle.Projection.nonnegative
#check Triangle.Bundle.uniform
#print axioms Triangle.Bundle.uniform
#check Triangle.Loads.balance
#print axioms Triangle.Loads.balance
#check Triangle.Loads.row_total
#print axioms Triangle.Loads.row_total
#check Triangle.Loads.starts
#print axioms Triangle.Loads.starts
#check Triangle.Loads.start_for
#print axioms Triangle.Loads.start_for
#check Triangle.Loads.unique_start
#print axioms Triangle.Loads.unique_start
#check Triangle.Loads.silent
#print axioms Triangle.Loads.silent
#check Triangle.Loads.pair
#print axioms Triangle.Loads.pair
#check Triangle.Loads.clique
#print axioms Triangle.Loads.clique
#check Triangle.Wheel.back
#print axioms Triangle.Wheel.back
#check Triangle.Loads.slot
#print axioms Triangle.Loads.slot
#check Triangle.Loads.target
#print axioms Triangle.Loads.target
#check Triangle.Loads.accounting
#print axioms Triangle.Loads.accounting
#check Triangle.Loads.three
#print axioms Triangle.Loads.three
#check Triangle.Loads.peak
#print axioms Triangle.Loads.peak
#check Triangle.Loads.smaller
#print axioms Triangle.Loads.smaller
#check Triangle.Projection.paths
#print axioms Triangle.Projection.paths
#check Triangle.Projection.cover
#print axioms Triangle.Projection.cover
#check Triangle.Projection.smaller
#print axioms Triangle.Projection.smaller
#check Triangle.Collapse.compose
#print axioms Triangle.Collapse.compose
#check Triangle.contract
#print axioms Triangle.contract
#check Triangle.prime_collapse
#print axioms Triangle.prime_collapse
#check Triangle.ActiveCore.skeleton
#print axioms Triangle.ActiveCore.skeleton
#check Triangle.Skeleton.shortcut
#print axioms Triangle.Skeleton.shortcut
#check Triangle.Skeleton.patterns
#print axioms Triangle.Skeleton.patterns
#check Triangle.Skeleton.irregular
#print axioms Triangle.Skeleton.irregular
#check Triangle.Skeleton.nested
#print axioms Triangle.Skeleton.nested
#check Triangle.Skeleton.exclude
#print axioms Triangle.Skeleton.exclude
#check Triangle.Skeleton.eight
#print axioms Triangle.Skeleton.eight
#check Triangle.Obstruction.connected
#print axioms Triangle.Obstruction.connected
#check Triangle.Obstruction.deletion
#print axioms Triangle.Obstruction.deletion
#check Triangle.Obstruction.close
#print axioms Triangle.Obstruction.close
#check Triangle.Obstruction.predecessor
#print axioms Triangle.Obstruction.predecessor
#check Triangle.Residual.boundary_squares
#print axioms Triangle.Residual.boundary_squares
#check Triangle.Obstruction.overlap
#print axioms Triangle.Obstruction.overlap
#check Triangle.Obstruction.active
#print axioms Triangle.Obstruction.active
#check Triangle.Obstruction.prime_rows
#print axioms Triangle.Obstruction.prime_rows
#check Triangle.Obstruction.alternatives
#print axioms Triangle.Obstruction.alternatives
#check Triangle.triangle_or_smaller
#print axioms Triangle.triangle_or_smaller
#check Triangle.triangle_or_smaller_of_seven
#print axioms Triangle.triangle_or_smaller_of_seven
#check Triangle.trim_for_frontier
#print axioms Triangle.trim_for_frontier
#check Triangle.smaller_bound
#print axioms Triangle.smaller_bound
#check Triangle.frontier_suffices
#print axioms Triangle.frontier_suffices
#check Triangle.triangle_iff_frontier
#print axioms Triangle.triangle_iff_frontier

open Lean in
run_cmd do
  let env ← getEnv
  for (root,expected) in [(`OAI,43),(`Triangle,8),(`ExceptionCase,9),(`Independent,5),(`Adjacent,3),(`Tiers,12),(`Seven,9),(`Local,3),(`Descent,32)] do
    let mut names : Std.HashSet Name := {}
    let mut count := 0
    for (decl, ci) in env.constants.toList do
      if let some idx := env.getModuleIdxFor? decl then
        let mod := env.header.moduleNames[idx.toNat]!
        if mod.getRoot == root then
          names := names.insert mod
          if ci matches .axiomInfo _ then
            throwError m!"Unexpected axiom {decl}"
          if ci matches .thmInfo _ then
            for ax in ← collectAxioms decl do
              unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
                throwError m!"{decl} depends on {ax}"
            count := count + 1
    unless names.size == expected do
      throwError m!"Unexpected audit scope for {root}: {names.size} modules"
    logInfo m!"{root}: passed {count} theorem declarations including helpers in {names.size} modules."
