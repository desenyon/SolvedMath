import Positive
import DiscountTest
import StrictPrice
import ResponseCover
import WalkTest
import DeleteWalk
import Fractional
import Lean

#print Triangle.Strict.Response
#print Triangle.Strict.Reflects
#print Triangle.Strict.Levels
#print Triangle.Strict.Least
#print Triangle.Strict.traceStep
#print Triangle.Strict.walkTest
#print Triangle.Strict.remainingArcs
#check Triangle.Strict.Response.positive_off
#print axioms Triangle.Strict.Response.positive_off
#check Triangle.Strict.Reflects.positive_off
#print axioms Triangle.Strict.Reflects.positive_off
#check Triangle.Strict.Least.strict_half
#print axioms Triangle.Strict.Least.strict_half
#check Triangle.Strict.Least.erase_rigid
#print axioms Triangle.Strict.Least.erase_rigid
#check Triangle.Strict.Least.unshared_test
#print axioms Triangle.Strict.Least.unshared_test
#check Triangle.Strict.Least.unshared_strict
#print axioms Triangle.Strict.Least.unshared_strict
#check Triangle.Strict.Least.unshared_hits
#print axioms Triangle.Strict.Least.unshared_hits
#check Triangle.Strict.Least.unshared_triple
#print axioms Triangle.Strict.Least.unshared_triple
#check Triangle.Strict.Least.indegree_two_strict
#print axioms Triangle.Strict.Least.indegree_two_strict
#check Triangle.Strict.Least.outdegree_two_strict
#print axioms Triangle.Strict.Least.outdegree_two_strict
#check Triangle.Strict.Least.biclique_positive
#print axioms Triangle.Strict.Least.biclique_positive
#check Triangle.Strict.Least.biclique_nonnegative
#print axioms Triangle.Strict.Least.biclique_nonnegative
#check Triangle.Strict.Least.response_inter
#print axioms Triangle.Strict.Least.response_inter
#check Triangle.Strict.Least.two_cover_price
#print axioms Triangle.Strict.Least.two_cover_price
#check Triangle.Strict.Response.primitive
#print axioms Triangle.Strict.Response.primitive
#check Triangle.Strict.Response.walk_step
#print axioms Triangle.Strict.Response.walk_step
#check Triangle.Strict.Response.walk
#print axioms Triangle.Strict.Response.walk
#check Triangle.Strict.walk_one
#print axioms Triangle.Strict.walk_one
#check Triangle.Strict.walk_two
#print axioms Triangle.Strict.walk_two
#check Triangle.Strict.Least.deletion_response
#print axioms Triangle.Strict.Least.deletion_response
#check Triangle.Strict.Least.deletion_congruences
#print axioms Triangle.Strict.Least.deletion_congruences
#check Triangle.Strict.Least.deleted_strict
#print axioms Triangle.Strict.Least.deleted_strict

#check Triangle.Strict.Least.predecessor_packing
#print axioms Triangle.Strict.Least.predecessor_packing
#check Triangle.Strict.Least.light_predecessor
#print axioms Triangle.Strict.Least.light_predecessor
#check Triangle.Strict.Least.fractional_cover
#print axioms Triangle.Strict.Least.fractional_cover
#check Triangle.Strict.Least.fractional_cover_price
#print axioms Triangle.Strict.Least.fractional_cover_price

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let scope := #[`Positive, `DiscountTest, `StrictPrice, `ResponseCover, `WalkTest, `DeleteWalk, `Fractional]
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
