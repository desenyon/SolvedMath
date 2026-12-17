import Merged
import Lean

#print Triangle.TriangleCase
#print Triangle.Strict.Single
#print Triangle.Strict.portion
#print Triangle.Strict.permitted
#print Triangle.Strict.discard
#print Triangle.Strict.kept
#print Triangle.Strict.replaceAt
#print Triangle.Strict.commonReceivers
#print Triangle.Strict.loadU
#print Triangle.Strict.allReceive
#print Triangle.Strict.cappedSum
#print Triangle.Strict.crossProduct
#print Triangle.Strict.localUnion
#print Triangle.Strict.MergeLimits
#print Triangle.Strict.MergeCase
#check Triangle.Strict.Least.two_parts
#print axioms Triangle.Strict.Least.two_parts
#check Triangle.Strict.Single.account
#print axioms Triangle.Strict.Single.account
#check Triangle.Strict.Single.reweight
#print axioms Triangle.Strict.Single.reweight
#check Triangle.Strict.Single.selection
#print axioms Triangle.Strict.Single.selection
#check Triangle.Strict.Single.loose_selection
#print axioms Triangle.Strict.Single.loose_selection
#check Triangle.Strict.Single.bypass_set
#print axioms Triangle.Strict.Single.bypass_set
#check Triangle.Strict.Single.retain
#print axioms Triangle.Strict.Single.retain
#check Triangle.Strict.Least.modified
#print axioms Triangle.Strict.Least.modified
#check Triangle.Strict.replacement_free
#print axioms Triangle.Strict.replacement_free
#check Triangle.Strict.Least.one_vertex
#print axioms Triangle.Strict.Least.one_vertex
#check Triangle.Strict.Single.compress
#print axioms Triangle.Strict.Single.compress
#check Triangle.Strict.Single.compress_set
#print axioms Triangle.Strict.Single.compress_set
#check Triangle.Strict.count_above
#print axioms Triangle.Strict.count_above
#check Triangle.Strict.threshold_sum
#print axioms Triangle.Strict.threshold_sum
#check Triangle.Strict.Single.tail_three
#print axioms Triangle.Strict.Single.tail_three
#check Triangle.Strict.Single.tail_one
#print axioms Triangle.Strict.Single.tail_one
#check Triangle.Strict.Single.capped
#print axioms Triangle.Strict.Single.capped
#check Triangle.Strict.Single.capped_strong
#print axioms Triangle.Strict.Single.capped_strong
#check Triangle.Strict.Single.product_lower
#print axioms Triangle.Strict.Single.product_lower
#check Triangle.Strict.Single.product_strong
#print axioms Triangle.Strict.Single.product_strong
#check Triangle.Strict.Levels.deletion_row
#print axioms Triangle.Strict.Levels.deletion_row
#check Triangle.Strict.Least.absorb
#print axioms Triangle.Strict.Least.absorb
#check Triangle.Strict.Least.biclique
#print axioms Triangle.Strict.Least.biclique
#check Triangle.Strict.Least.pair_union
#print axioms Triangle.Strict.Least.pair_union
#check Triangle.Strict.Least.pair_private
#print axioms Triangle.Strict.Least.pair_private
#check Triangle.Strict.Least.pair_predecessors
#print axioms Triangle.Strict.Least.pair_predecessors
#check Triangle.Strict.Least.arc_private
#print axioms Triangle.Strict.Least.arc_private
#check Triangle.Strict.Least.head_cap
#print axioms Triangle.Strict.Least.head_cap
#check Triangle.Strict.Least.pair_neutral
#print axioms Triangle.Strict.Least.pair_neutral
#check Triangle.Strict.Least.pair_score
#print axioms Triangle.Strict.Least.pair_score
#check Triangle.Strict.Least.pair_spread
#print axioms Triangle.Strict.Least.pair_spread
#check Triangle.Strict.Least.two_sinks
#print axioms Triangle.Strict.Least.two_sinks
#check Triangle.Strict.Least.few_sinks
#print axioms Triangle.Strict.Least.few_sinks
#check Triangle.Strict.Packed.merge_limits
#print axioms Triangle.Strict.Packed.merge_limits
#check Triangle.Strict.triangle_iff_merge
#print axioms Triangle.Strict.triangle_iff_merge

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let scope := #[`TwoParts,`Reweight,`Retained,`Replacement,`OneVertex,`Compression,`ThresholdSum,`Heavy,`ProductBound,`Absorption,`PairMass,`PairScore,`MergeLimits,`Merged]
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
