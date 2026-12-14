import Frontiers
import Lean
#print Ice.w
#print Ice.scale
#print Ice.normAdj
#check Ice.pinned
#check Ice.signed
#check Ice.minimum
#check Ice.pivotSum
#check Ice.remainders
#check Ice.sharpLoss
#check Ice.schur
#check Ice.harmonic
#check Ice.convergence
#print Four.lift
#print Four.compareLocal
#print Four.mom
#check Four.first
#check Four.second
#check Four.sharp
#check Four.strict
#check Four.compare
#check Four.switched
#check Four.readFive
#check Palette.ratio
#check Palette.binary
#check Palette.rank
#check Palette.tangent
#check Palette.incidence
#check Palette.penalty
#check Palette.cancel
#print axioms Ice.pinned
#print axioms Ice.signed
#print axioms Ice.minimum
#print axioms Ice.pivotSum
#print axioms Ice.remainders
#print axioms Ice.sharpLoss
#print axioms Ice.schur
#print axioms Ice.harmonic
#print axioms Ice.convergence
#print axioms Four.first
#print axioms Four.exactCoeff
#print axioms Four.second
#print axioms Four.strict
#print axioms Four.sharp
#print axioms Four.inverse
#print axioms Four.compare
#print axioms Four.switched
#print axioms Four.readFive
#print axioms Palette.ratio
#print axioms Palette.binary
#print axioms Palette.rank
#print axioms Palette.tangent
#print axioms Palette.incidence
#print axioms Palette.penalty
#print axioms Palette.cancel
#print Ice.orientations
#print Ice.rho
#print Ice.estimate
#print Palette.valid
#print Palette.count
#print Palette.rate
#print Palette.M
#print Palette.B
#print Four.cell
#print Four.covered
#print Four.block
#print Torus.orientIntegral
#print Torus.colorIntegral
#print Stars.Host
#print Palette.attainable
#print Palette.monochromatic
#print Palette.slack
#print Palette.ways
#print Palette.term
#print Palette.peak
#print Torus.cost
#print Ice.loss
#print Ice.H
#print Ice.IntegralBound
#check Ice.tail_count
#check Ice.pauling_lower
#check Ice.exists_orientation
#check Ice.entropy_identity
#check Ice.entropy_lower
#check Four.switch_graph
#check Stars.Host.lifted4
#check Four.major_bound
#check Four.transfer
#check Four.fifth_moment
#check Four.sharp_upper
#check Four.extremal_upper
#check Four.block_count
#check Four.exact_multiple
#check Four.growth
#check Four.readStrict
#check Four.reduced_blocks
#check Four.repaint
#check Four.last_edge
#check Four.equality
#check Palette.multiply
#check Palette.degree_cap
#check Palette.maximum
#check Palette.limit
#check Palette.graph_le
#check Torus.extraction
#check Torus.orientation_integral
#check Torus.profile_integral
#check Palette.forbidden_iff
#check Four.finite_lower
#check Four.main
#check Ice.wallis_identity
#check Ice.central_lower
#check Ice.entropy_of_integral
#check Ice.harmonic_bound
#check Ice.pauling_of_integral
#check Ice.limit_of_integrals
#check Palette.record_exists
#check Palette.count_integral
#check Palette.incidence_graph
#check Palette.step_sign
#check Palette.peak_max
#check Torus.pair_identity
#check Torus.rotation
#check Torus.majorize
#check Torus.quadratic_integral
#check Torus.orientation_quadratic
#check Torus.color_quadratic
#check Ice.principal
#print axioms Ice.tail_count
#print axioms Ice.pauling_lower
#print axioms Ice.exists_orientation
#print axioms Ice.entropy_identity
#print axioms Ice.entropy_lower
#print axioms Four.switch_graph
#print axioms Stars.Host.lifted4
#print axioms Four.major_bound
#print axioms Four.transfer
#print axioms Four.fifth_moment
#print axioms Four.sharp_upper
#print axioms Four.extremal_upper
#print axioms Four.block_count
#print axioms Four.exact_multiple
#print axioms Four.growth
#print axioms Four.readStrict
#print axioms Four.reduced_blocks
#print axioms Four.repaint
#print axioms Four.last_edge
#print axioms Four.equality
#print axioms Palette.multiply
#print axioms Palette.degree_cap
#print axioms Palette.maximum
#print axioms Palette.limit
#print axioms Palette.graph_le
#print axioms Torus.extraction
#print axioms Torus.orientation_integral
#print axioms Torus.profile_integral
#print axioms Palette.forbidden_iff
#print axioms Four.finite_lower
#print axioms Four.main
#print axioms Ice.wallis_identity
#print axioms Ice.central_lower
#print axioms Ice.entropy_of_integral
#print axioms Ice.harmonic_bound
#print axioms Ice.pauling_of_integral
#print axioms Ice.limit_of_integrals
#print axioms Palette.record_exists
#print axioms Palette.count_integral
#print axioms Palette.incidence_graph
#print axioms Palette.step_sign
#print axioms Palette.peak_max
#print axioms Torus.pair_identity
#print axioms Torus.rotation
#print axioms Torus.majorize
#print axioms Torus.quadratic_integral
#print axioms Torus.orientation_quadratic
#print axioms Torus.color_quadratic
#print axioms Ice.principal
#print Ice.chord
#print Ice.J
#print Ice.site
#print Ice.price
#print Ice.SiteBound
#print Ice.binaryConstant
#print Ice.minor
#print Ice.Reduced
#print Ice.logCost
#print Ice.lead
#print Ice.allowance
#print Ice.multiB
#print Ice.multiL
#print Ice.wave
#print Ice.embed
#print Ice.feature
#print Ice.dev
#print Ice.pin
#print Ice.signedIntegral
#print Ice.integrandS
#print Ice.edgeValue
#print Ice.pad
#print Ice.cq
#print Ice.siteLog
#print Ice.complete
#print Ice.RT
#print Ice.baseline
#print Ice.TournamentInput
#print Palette.localBound
#print Palette.trim
#print Palette.baseLog
#print Palette.scale
#print Palette.margin
#print Cube.double
#print Cube.counts
#print Cube.Z
#print Cube.marginal
#print Cube.hist
#print Cube.total
#print Cube.W
#print Cube.center
#print Cube.penalty
#print Cube.distinctTerm
#print Cube.logLoss
#check Ice.chord_moment
#print axioms Ice.chord_moment
#check Ice.central_upper
#print axioms Ice.central_upper
#check Ice.series_bound
#print axioms Ice.series_bound
#check Ice.chord_bound
#print axioms Ice.chord_bound
#check Ice.one_site
#print axioms Ice.one_site
#check Ice.minor_step
#print axioms Ice.minor_step
#check Ice.Reduced.advance
#print axioms Ice.Reduced.advance
#check Ice.graph_funded
#print axioms Ice.graph_funded
#check Ice.spend
#print axioms Ice.spend
#check Ice.Pair.step
#print axioms Ice.Pair.step
#check Ice.complete_square
#print axioms Ice.complete_square
#check Ice.plane_step
#print axioms Ice.plane_step
#check Ice.single_integral
#print axioms Ice.single_integral
#check Ice.eliminate
#print axioms Ice.eliminate
#check Ice.graph_energy
#print axioms Ice.graph_energy
#check Ice.graph_integral
#print axioms Ice.graph_integral
#check Ice.integral_binary
#print axioms Ice.integral_binary
#check Ice.pauling
#print axioms Ice.pauling
#check Ice.pauling_limit
#print axioms Ice.pauling_limit
#check Ice.variance
#print axioms Ice.variance
#check Ice.scatter
#print axioms Ice.scatter
#check Ice.phase_reduce
#print axioms Ice.phase_reduce
#check Ice.unit_site
#print axioms Ice.unit_site
#check Ice.project_all
#print axioms Ice.project_all
#check Ice.any_site
#print axioms Ice.any_site
#check Ice.multi_site
#print axioms Ice.multi_site
#check Ice.pinned_site
#print axioms Ice.pinned_site
#check Ice.wave_cost
#print axioms Ice.wave_cost
#check Ice.principal_pos
#print axioms Ice.principal_pos
#check Ice.signed_integral
#print axioms Ice.signed_integral
#check Ice.gauge_integral
#print axioms Ice.gauge_integral
#check Ice.theorem_two
#print axioms Ice.theorem_two
#check Ice.leading
#print axioms Ice.leading
#check Ice.complete_degree
#print axioms Ice.complete_degree
#check Ice.comparison
#print axioms Ice.comparison
#check Palette.flatten
#print axioms Palette.flatten
#check Palette.color_bound
#print axioms Palette.color_bound
#check Palette.prescribed
#print axioms Palette.prescribed
#check Palette.finite_upper
#print axioms Palette.finite_upper
#check Palette.trim_count
#print axioms Palette.trim_count
#check Palette.trim_positive
#print axioms Palette.trim_positive
#check Palette.host_upper
#print axioms Palette.host_upper
#check Palette.growth_upper
#print axioms Palette.growth_upper
#check Palette.scale_large
#print axioms Palette.scale_large
#check Palette.large_deficit
#print axioms Palette.large_deficit
#check Palette.small_deficit
#print axioms Palette.small_deficit
#check Palette.scale_eq
#print axioms Palette.scale_eq
#check Palette.fixed_upper
#print axioms Palette.fixed_upper
#check Cube.reflected
#print axioms Cube.reflected
#check Cube.collapse
#print axioms Cube.collapse
#check Cube.doubling
#print axioms Cube.doubling
#check Cube.witness
#print axioms Cube.witness
#check Cube.Z_allowed
#print axioms Cube.Z_allowed
#check Cube.finite_lower
#print axioms Cube.finite_lower
#check Cube.common_lower
#print axioms Cube.common_lower
#check Cube.factorial_words
#print axioms Cube.factorial_words
#check Cube.word_bound
#print axioms Cube.word_bound
#check Cube.bulk
#print axioms Cube.bulk
#check Cube.stirling_error
#print axioms Cube.stirling_error
#check Cube.center_log
#print axioms Cube.center_log
#check Cube.scaled_words
#print axioms Cube.scaled_words
#check Cube.fixed_lower
#print axioms Cube.fixed_lower
#check Palette.fixed_palette
#print axioms Palette.fixed_palette
#check Palette.binary_scale
#print axioms Palette.binary_scale
#check Palette.binary_palette
#print axioms Palette.binary_palette
#check Cube.distinct_words
#print axioms Cube.distinct_words
#check Cube.distinct_lower
#print axioms Cube.distinct_lower
#check Cube.sqrt_gain
#print axioms Cube.sqrt_gain
#check Cube.many_lower
#print axioms Cube.many_lower
/- Inspect the actual dependencies of the compiled theorems, including
   private declarations and theorems generated by the elaborator. -/
set_option maxHeartbeats 60000000 in
open Lean in
run_cmd do
  let env ← getEnv
  let mut counts : Std.HashMap Name Nat := {}
  let mut state : CollectAxioms.State := {}
  for (decl, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? decl then
      let mod := env.header.moduleNames[idx.toNat]!
      if mod.getRoot == `Frontiers then
        if ci matches .thmInfo _ then
          -- Share the visited set across proofs. Each dependency is checked once.
          let (_, next) := ((CollectAxioms.collect decl).run env).run state
          state := next
          for ax in state.axioms do
            unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
              throwError m!"{decl} depends on {ax}"
          counts := counts.insert mod (counts.getD mod 0 + 1)
  unless counts.size = 75 do
    throwError m!"Expected 75 Frontiers modules with theorems. Found {counts.size}."
  let total := counts.toList.foldl (fun n p => n + p.2) 0
  logInfo m!"All {total} theorem declarations in {counts.size} Frontiers modules passed, including generated helpers."
