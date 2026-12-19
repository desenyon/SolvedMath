import TopPairs
import Lean

#print Frankl.Conjecture
#print Frankl.Closed
#print Frankl.Active
#print Frankl.Abundant
#print Frankl.Table
#print Frankl.Rising
#print Frankl.Weighted
#print Frankl.RealVersion
#print Frankl.Mass
#print Frankl.Common
#print Frankl.Universal
#print Frankl.Simultaneous
#print Frankl.Reversal
#print Frankl.BrokenPair
#print Frankl.Constrained
#print Frankl.Restricted
#print Frankl.Allowance
#print Frankl.CutCost
#print Frankl.CostRule
#print Frankl.Narrow
#print Frankl.DenseCase
#print Frankl.Obstacle.Deletion
#print Frankl.Obstacle.Shares
#print Frankl.Least
#print Frankl.Boundary
#print Frankl.ChoiceAt
#print Frankl.Triggers
#print Frankl.Pattern
#print Frankl.Refined
#print Frankl.SeventhsCase
#print Frankl.variation
#print Frankl.pairGap
#print Frankl.pairedTest
#print Frankl.Flat
#print Frankl.Bottom
#print Frankl.Avoids
#print Frankl.Pinned
#print Frankl.Anchored
#print Frankl.Everywhere
#print Frankl.NoSmaller
#print Frankl.UpperRows
#print Frankl.entries
#print Frankl.TestAll
#print Frankl.TestOne
#print Frankl.Screened
#print Frankl.ScreenedCase
#print Frankl.Palette.P
#print Frankl.Palette.F
#print Frankl.Palette.Counter
#print Frankl.Palette.Works
#print Frankl.Joint.Fixed
#print Frankl.Joint.Adaptive
#print Frankl.Joint.Certificate
#print Frankl.Joint.Possible
#print Frankl.Joint.FailureTest
#print Frankl.Joint.Transfer
#print Frankl.Joint.Block
#print Frankl.Twins.Twin
#print Frankl.Twins.One
#print Frankl.Twins.Deficit
#print Frankl.Twins.UnitCost
#print Frankl.Twins.Full
#print Frankl.Twins.Light
#print Frankl.Cube.edges
#print Frankl.Cube.N
#print Frankl.Cube.rebate
#print Frankl.Cube.Stable
#print Frankl.Cube.middle
#print Frankl.Cube.Small
#print Frankl.Cube.Ceiling
#print Frankl.Cube.free
#print Frankl.Cube.Face
#print Frankl.Cube.Step
#print Frankl.Cube.component
#print Frankl.Cube.hits
#print Frankl.Cube.blocked
#print Frankl.Cube.Partners
#print Frankl.Cube.available
#print Frankl.upperSlice
#print Frankl.sliceSources
#print Frankl.choices
#print Frankl.profileSources
#print Frankl.profileCell
#print Frankl.highPairs
#print Frankl.CoveringCheck.eight
#check Frankl.dyadic
#print axioms Frankl.dyadic
#check Frankl.rounded
#print axioms Frankl.rounded
#check Frankl.all_copies
#print axioms Frankl.all_copies
#check Frankl.variance
#print axioms Frankl.variance
#check Frankl.endpoints
#print axioms Frankl.endpoints
#check Frankl.large_loss
#print axioms Frankl.large_loss
#check Frankl.stable_sign
#print axioms Frankl.stable_sign
#check Frankl.weighted_iff
#print axioms Frankl.weighted_iff
#check Frankl.real_iff
#print axioms Frankl.real_iff
#check Frankl.tilt
#print axioms Frankl.tilt
#check Frankl.ConeOfTests.distribution
#print axioms Frankl.ConeOfTests.distribution
#check Frankl.universal_iff
#print axioms Frankl.universal_iff
#check Frankl.simultaneous_iff
#print axioms Frankl.simultaneous_iff
#check Frankl.choose_least
#print axioms Frankl.choose_least
#check Frankl.Common.cross
#print axioms Frankl.Common.cross
#check Frankl.Failure.reversal
#print axioms Frankl.Failure.reversal
#check Frankl.Reversal.pair
#print axioms Frankl.Reversal.pair
#check Frankl.Least.one_drop
#print axioms Frankl.Least.one_drop
#check Frankl.restricted_iff
#print axioms Frankl.restricted_iff
#check Frankl.allowance_iff
#print axioms Frankl.allowance_iff
#check Frankl.Allowance.transfer
#print axioms Frankl.Allowance.transfer
#check Frankl.Rows.charge
#print axioms Frankl.Rows.charge
#check Frankl.Rows.half_allowance
#print axioms Frankl.Rows.half_allowance
#check Frankl.Least.arbitrary
#print axioms Frankl.Least.arbitrary
#check Frankl.Least.transfer
#print axioms Frankl.Least.transfer
#check Frankl.Least.coatom
#print axioms Frankl.Least.coatom
#check Frankl.Least.least_bound
#print axioms Frankl.Least.least_bound
#check Frankl.Least.two_fifths
#print axioms Frankl.Least.two_fifths
#check Frankl.CutCost.estimate
#print axioms Frankl.CutCost.estimate
#check Frankl.Rows.cost_rule
#print axioms Frankl.Rows.cost_rule
#check Frankl.dense_iff
#print axioms Frankl.dense_iff
#check Frankl.Obstacle.base
#print axioms Frankl.Obstacle.base
#check Frankl.Obstacle.blue_closed
#print axioms Frankl.Obstacle.blue_closed
#check Frankl.Obstacle.box_sum
#print axioms Frankl.Obstacle.box_sum
#check Frankl.Obstacle.counts
#print axioms Frankl.Obstacle.counts
#check Frankl.Obstacle.negative
#print axioms Frankl.Obstacle.negative
#check Frankl.Obstacle.clash
#print axioms Frankl.Obstacle.clash
#check Frankl.Obstacle.deletion
#print axioms Frankl.Obstacle.deletion
#check Frankl.Obstacle.sizes
#print axioms Frankl.Obstacle.sizes
#check Frankl.Obstacle.obstruction
#print axioms Frankl.Obstacle.obstruction
#check Frankl.Least.row_count_bound
#print axioms Frankl.Least.row_count_bound
#check Frankl.Rows.test_mass
#print axioms Frankl.Rows.test_mass
#check Frankl.Least.lower_wins
#print axioms Frankl.Least.lower_wins
#check Frankl.Rows.price_ok
#print axioms Frankl.Rows.price_ok
#check Frankl.price_sum
#print axioms Frankl.price_sum
#check Frankl.Least.switch_bound
#print axioms Frankl.Least.switch_bound
#check Frankl.Least.three_sevenths
#print axioms Frankl.Least.three_sevenths
#check Frankl.Rows.share_ok
#print axioms Frankl.Rows.share_ok
#check Frankl.Least.gain
#print axioms Frankl.Least.gain
#check Frankl.Boundary.regular
#print axioms Frankl.Boundary.regular
#check Frankl.Boundary.fixed
#print axioms Frankl.Boundary.fixed
#check Frankl.Boundary.no_double
#print axioms Frankl.Boundary.no_double
#check Frankl.Boundary.trigger
#print axioms Frankl.Boundary.trigger
#check Frankl.Boundary.inside
#print axioms Frankl.Boundary.inside
#check Frankl.Boundary.sparse
#print axioms Frankl.Boundary.sparse
#check Frankl.Least.direction
#print axioms Frankl.Least.direction
#check Frankl.Boundary.payable
#print axioms Frankl.Boundary.payable
#check Frankl.Boundary.positive_law
#print axioms Frankl.Boundary.positive_law
#check Frankl.Boundary.missed
#print axioms Frankl.Boundary.missed
#check Frankl.Boundary.covers
#print axioms Frankl.Boundary.covers
#check Frankl.Boundary.triple
#print axioms Frankl.Boundary.triple
#check Frankl.Boundary.floor
#print axioms Frankl.Boundary.floor
#check Frankl.Boundary.tied
#print axioms Frankl.Boundary.tied
#check Frankl.Boundary.belongs
#print axioms Frankl.Boundary.belongs
#check Frankl.Boundary.double
#print axioms Frankl.Boundary.double
#check Frankl.Boundary.pattern
#print axioms Frankl.Boundary.pattern
#check Frankl.Least.refined
#print axioms Frankl.Least.refined
#check Frankl.sevenths_iff
#print axioms Frankl.sevenths_iff
#check Frankl.paired_sum
#print axioms Frankl.paired_sum
#check Frankl.Least.pair_bound
#print axioms Frankl.Least.pair_bound
#check Frankl.Least.variation_bound
#print axioms Frankl.Least.variation_bound
#check Frankl.Least.step_bound
#print axioms Frankl.Least.step_bound
#check Frankl.Boundary.flat
#print axioms Frankl.Boundary.flat
#check Frankl.Boundary.top_tie
#print axioms Frankl.Boundary.top_tie
#check Frankl.Least.pad
#print axioms Frankl.Least.pad
#check Frankl.Least.bottom_bound
#print axioms Frankl.Least.bottom_bound
#check Frankl.Boundary.empty_eq
#print axioms Frankl.Boundary.empty_eq
#check Frankl.Boundary.all_pos
#print axioms Frankl.Boundary.all_pos
#check Frankl.Least.smaller_pad
#print axioms Frankl.Least.smaller_pad
#check Frankl.Least.avoid_bound
#print axioms Frankl.Least.avoid_bound
#check Frankl.Boundary.avoids
#print axioms Frankl.Boundary.avoids
#check Frankl.Rows.two_laws
#print axioms Frankl.Rows.two_laws
#check Frankl.Least.laws
#print axioms Frankl.Least.laws
#check Frankl.Least.pinned
#print axioms Frankl.Least.pinned
#check Frankl.Table.average
#print axioms Frankl.Table.average
#check Frankl.Least.everywhere
#print axioms Frankl.Least.everywhere
#check Frankl.Common.anchor
#print axioms Frankl.Common.anchor
#check Frankl.Table.through_first
#print axioms Frankl.Table.through_first
#check Frankl.Table.descent
#print axioms Frankl.Table.descent
#check Frankl.Table.count_entries
#print axioms Frankl.Table.count_entries
#check Frankl.Everywhere.upper
#print axioms Frankl.Everywhere.upper
#check Frankl.by_layers
#print axioms Frankl.by_layers
#check Frankl.Table.layer_variation
#print axioms Frankl.Table.layer_variation
#check Frankl.Table.everywhere_iff
#print axioms Frankl.Table.everywhere_iff
#check Frankl.Table.anchored_iff
#print axioms Frankl.Table.anchored_iff
#check Frankl.Table.finite_descent
#print axioms Frankl.Table.finite_descent
#check Frankl.Boundary.all_unit
#print axioms Frankl.Boundary.all_unit
#check Frankl.Boundary.lower_side
#print axioms Frankl.Boundary.lower_side
#check Frankl.Boundary.lower_total
#print axioms Frankl.Boundary.lower_total
#check Frankl.Least.screen_pad
#print axioms Frankl.Least.screen_pad
#check Frankl.screened_iff
#print axioms Frankl.screened_iff
#check Frankl.Table.adjoin
#print axioms Frankl.Table.adjoin
#check Frankl.Eight.small
#print axioms Frankl.Eight.small
#check Frankl.Eight.low
#print axioms Frankl.Eight.low
#check Frankl.Eight.proj
#print axioms Frankl.Eight.proj
#check Frankl.Eight.counts
#print axioms Frankl.Eight.counts
#check Frankl.Eight.limited
#print axioms Frankl.Eight.limited
#check Frankl.Eight.obstruction
#print axioms Frankl.Eight.obstruction
#check Frankl.Palette.closed
#print axioms Frankl.Palette.closed
#check Frankl.Palette.p_count
#print axioms Frankl.Palette.p_count
#check Frankl.Palette.red_count
#print axioms Frankl.Palette.red_count
#check Frankl.Palette.ordinary_count
#print axioms Frankl.Palette.ordinary_count
#check Frankl.Palette.gap_score
#print axioms Frankl.Palette.gap_score
#check Frankl.Palette.no_fixed_share
#print axioms Frankl.Palette.no_fixed_share
#check Frankl.Palette.equal_share
#print axioms Frankl.Palette.equal_share
#check Frankl.Joint.duality
#print axioms Frankl.Joint.duality
#check Frankl.Joint.possible_adaptive
#print axioms Frankl.Joint.possible_adaptive
#check Frankl.Joint.possible_dual
#print axioms Frankl.Joint.possible_dual
#check Frankl.Joint.FailureTest.projection
#print axioms Frankl.Joint.FailureTest.projection
#check Frankl.Joint.block_iff
#print axioms Frankl.Joint.block_iff
#check Frankl.Joint.Block.uniform
#print axioms Frankl.Joint.Block.uniform
#check Frankl.Joint.Transfer.all
#print axioms Frankl.Joint.Transfer.all
#check Frankl.Joint.endpoint
#print axioms Frankl.Joint.endpoint
#check Frankl.Joint.Possible.bound
#print axioms Frankl.Joint.Possible.bound
#check Frankl.Least.three
#print axioms Frankl.Least.three
#check Frankl.Least.four_or_tests
#print axioms Frankl.Least.four_or_tests
#check Frankl.Boundary.threshold
#print axioms Frankl.Boundary.threshold
#check Frankl.Boundary.agree
#print axioms Frankl.Boundary.agree
#check Frankl.Palette.count_cost
#print axioms Frankl.Palette.count_cost
#check Frankl.Palette.fill_bound
#print axioms Frankl.Palette.fill_bound
#check Frankl.Palette.rest_nonneg
#print axioms Frankl.Palette.rest_nonneg
#check Frankl.Palette.spare_credit
#print axioms Frankl.Palette.spare_credit
#check Frankl.Palette.payout
#print axioms Frankl.Palette.payout
#check Frankl.Palette.score_lift
#print axioms Frankl.Palette.score_lift
#check Frankl.Palette.gain
#print axioms Frankl.Palette.gain
#check Frankl.Palette.adaptive
#print axioms Frankl.Palette.adaptive
#check Frankl.Palette.mixP_law
#print axioms Frankl.Palette.mixP_law
#check Frankl.Palette.below
#print axioms Frankl.Palette.below
#check Frankl.Palette.above
#print axioms Frankl.Palette.above
#check Frankl.Palette.sharp
#print axioms Frankl.Palette.sharp
#check Frankl.Twins.heavy_mass
#print axioms Frankl.Twins.heavy_mass
#check Frankl.Twins.split_score
#print axioms Frankl.Twins.split_score
#check Frankl.Twins.clipped
#print axioms Frankl.Twins.clipped
#check Frankl.Twins.one_block
#print axioms Frankl.Twins.one_block
#check Frankl.Twins.one_transfer
#print axioms Frankl.Twins.one_transfer
#check Frankl.Twins.normalize
#print axioms Frankl.Twins.normalize
#check Frankl.Twins.unpaid
#print axioms Frankl.Twins.unpaid
#check Frankl.Twins.two_light
#print axioms Frankl.Twins.two_light
#check Frankl.Twins.least_chain
#print axioms Frankl.Twins.least_chain
#check Frankl.Cube.cube
#print axioms Frankl.Cube.cube
#check Frankl.Cube.paired_eq
#print axioms Frankl.Cube.paired_eq
#check Frankl.Cube.many_edges
#print axioms Frankl.Cube.many_edges
#check Frankl.Cube.rate
#print axioms Frankl.Cube.rate
#check Frankl.Cube.weighted_rate
#print axioms Frankl.Cube.weighted_rate
#check Frankl.Cube.local_bound
#print axioms Frankl.Cube.local_bound
#check Frankl.Cube.saved
#print axioms Frankl.Cube.saved
#check Frankl.Cube.rate_cost
#print axioms Frankl.Cube.rate_cost
#check Frankl.Cube.strict_rate
#print axioms Frankl.Cube.strict_rate
#check Frankl.Cube.threshold
#print axioms Frankl.Cube.threshold
#check Frankl.Cube.many_rows
#print axioms Frankl.Cube.many_rows
#check Frankl.Cube.sparse
#print axioms Frankl.Cube.sparse
#check Frankl.Cube.above_sevenths
#print axioms Frankl.Cube.above_sevenths
#check Frankl.Cube.above_ninths
#print axioms Frankl.Cube.above_ninths
#check Frankl.Cube.inside_rate
#print axioms Frankl.Cube.inside_rate
#check Frankl.Cube.classes_rate
#print axioms Frankl.Cube.classes_rate
#check Frankl.Cube.interior_sum
#print axioms Frankl.Cube.interior_sum
#check Frankl.Cube.middle_loss
#print axioms Frankl.Cube.middle_loss
#check Frankl.Cube.inside_need
#print axioms Frankl.Cube.inside_need
#check Frankl.Cube.local_rate
#print axioms Frankl.Cube.local_rate
#check Frankl.Cube.local_threshold
#print axioms Frankl.Cube.local_threshold
#check Frankl.Cube.large_class
#print axioms Frankl.Cube.large_class
#check Frankl.Cube.outside_class
#print axioms Frankl.Cube.outside_class
#check Frankl.Cube.face
#print axioms Frankl.Cube.face
#check Frankl.Cube.Face.strengthen
#print axioms Frankl.Cube.Face.strengthen
#check Frankl.Cube.wide
#print axioms Frankl.Cube.wide
#check Frankl.Cube.component_stable
#print axioms Frankl.Cube.component_stable
#check Frankl.Cube.constant_on_component
#print axioms Frankl.Cube.constant_on_component
#check Frankl.Cube.large_component
#print axioms Frankl.Cube.large_component
#check Frankl.Cube.partner
#print axioms Frankl.Cube.partner
#check Frankl.Cube.doubles
#print axioms Frankl.Cube.doubles
#check Frankl.Cube.blocked_bound
#print axioms Frankl.Cube.blocked_bound
#check Frankl.Cube.choose_partners
#print axioms Frankl.Cube.choose_partners
#check Frankl.Cube.available_face
#print axioms Frankl.Cube.available_face
#check Frankl.Cube.total_available
#print axioms Frankl.Cube.total_available
#check Frankl.Cube.simultaneous
#print axioms Frankl.Cube.simultaneous
#check Frankl.Cube.winning
#print axioms Frankl.Cube.winning
#check Frankl.Cube.joint_face
#print axioms Frankl.Cube.joint_face
#check Frankl.Boundary.tight_slice
#print axioms Frankl.Boundary.tight_slice
#check Frankl.Common.level_lower
#print axioms Frankl.Common.level_lower
#check Frankl.Boundary.slice_descent
#print axioms Frankl.Boundary.slice_descent
#check Frankl.Twins.match_load
#print axioms Frankl.Twins.match_load
#check Frankl.Boundary.match_sources
#print axioms Frankl.Boundary.match_sources
#check Frankl.Boundary.profile_tight
#print axioms Frankl.Boundary.profile_tight
#check Frankl.Boundary.profile_matching
#print axioms Frankl.Boundary.profile_matching
#check Frankl.Boundary.positive_choices
#print axioms Frankl.Boundary.positive_choices
#check Frankl.Common.closed_exact
#print axioms Frankl.Common.closed_exact
#check Frankl.mem_profileCell
#print axioms Frankl.mem_profileCell
#check Frankl.Boundary.profile_count
#print axioms Frankl.Boundary.profile_count
#check Frankl.Common.full_count
#print axioms Frankl.Common.full_count
#check Frankl.Boundary.pair_tight
#print axioms Frankl.Boundary.pair_tight
#check Frankl.Boundary.high_count
#print axioms Frankl.Boundary.high_count
#check Frankl.Boundary.four_high
#print axioms Frankl.Boundary.four_high
#check Frankl.CoveringCheck.check
#print axioms Frankl.CoveringCheck.check

open Lean in
run_cmd do
  let env ← getEnv
  let mods : List Name := [`Frankl.Base, `Kit, `Dyadic, `Round, `Tensor, `Variance, `Bound, `Monotone, `Mass, `Separate, `Mix, `Universal, `Minimum, `Crossing, `Projection, `Delete, `Restriction, `Repair, `Charges, `Accounting, `Crown, `TwoFifths, `LocalCost, `Density, `Blocks, `Boxes, `Clash, `DeletionTest, `AllRows, `Lower, `Switch, `Saving, `Equality, `Triggers, `Overlap, `Direction, `Saturation, `Triple, `Extremes, `Sevenths, `PairGap, `Flat, `Pad, `Bottom, `Avoid, `TwoLaws, `Blend, `Everywhere, `Descent, `Crossings, `Layers, `Linear, `FiniteTests, `Balance, `Normalized, `Deterministic, `EightRows, `Palette, `ProductRows, `TwoBoxes, `Attach, `Columns, `Scale, `SmallLaws, `FixedShare, `Matrix, `Dual, `Targets, `Optimize, `Transfer, `Frontier, `LimitCases, `Payments, `Fill, `Surplus, `Payout, `Relabel, `Adapt, `RangeLaw, `Sharp, `Remainder, `Truncation, `OneTrace, `UnitCost, `Unpaid, `SupportLoss, `ThreeTwins, `CubeSplit, `CubeCount, `EdgeMass, `PowerRows, `CubeRate, `LocalEdges, `Sparse, `Subcube, `EdgeClasses, `Interior, `LocalRate, `Faces, `Components, `Partners, `Blocked, `Simultaneous, `JointFace, `TightSlice, `SliceMatching, `ProfileMatching, `CoveringCheck, `TopPairs]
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
    throwError m!"Unexpected audit scope {names.size} modules and {count} theorems"
  logInfo m!"Passed {count} theorem declarations including helpers in {names.size} modules."
