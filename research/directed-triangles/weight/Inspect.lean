import Improved
import Lean

#print Triangle.Expansion
#print Triangle.entering
#print Triangle.excess
#print Triangle.spreadCost
#print Triangle.shortage
#check Triangle.ArcDual.max_ratio
#check Triangle.ArcDual.restore
#check Triangle.Residual.finite_dual
#check Triangle.Residual.expansion
#check Triangle.simultaneous_expansion
#check Triangle.internal_expansion
#check Triangle.Expansion.budget
#check Triangle.Expansion.third
#check Triangle.Expansion.total_margin
#check Triangle.Expansion.total_excess
#check Triangle.spread_exact
#check Triangle.spread
#check Triangle.shortage_bound
#check Triangle.triangle_of_shortage
#check Triangle.triangle_of_one_shortage
#check Triangle.Frontier.shortages
#print axioms Triangle.spread_exact
#print axioms Triangle.spread
#print axioms Triangle.shortage_bound
#print axioms Triangle.triangle_of_shortage
#print axioms Triangle.triangle_of_one_shortage
#print axioms Triangle.Frontier.shortages

#check Triangle.Expansion.reserve
#check Triangle.Expansion.decrease
#check Triangle.Expansion.minimum
#check Triangle.capped_expansion
#check Triangle.seven_exact
#check Triangle.seven_spread
#check Triangle.seven_shortage
#check Triangle.seven_triangle_of_shortage
#check Triangle.seven_triangle_of_one_shortage
#check Triangle.Frontier.strong_shortages
#print axioms Triangle.capped_expansion
#print axioms Triangle.seven_exact
#print axioms Triangle.seven_spread
#print axioms Triangle.seven_shortage
#print axioms Triangle.seven_triangle_of_shortage
#print axioms Triangle.seven_triangle_of_one_shortage
#print axioms Triangle.Frontier.strong_shortages

open Lean in
run_cmd do
  let env ← getEnv
  let scope := #[`Slope,`Eliminate,`FiniteDual,`Expansion,`Interior,`Third,`Spread,`Shortfall,`Decrease,`Minimum,`Improved]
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
