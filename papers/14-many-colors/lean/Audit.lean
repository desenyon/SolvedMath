import Many
import Lean

#print Stars.Host
#print Palette.monochromatic
#print Palette.valid
#print Palette.count
#print Palette.attainable
#print Palette.M
#print Palette.rate
#print Palette.B
#print Many.rate
#print Many.leading
#print Many.allowance
#print Cube.center
#check Palette.forbidden_iff
#check Palette.maximum
#check Palette.limit
#check Cube.many_lower
#check Many.factors
#check Many.profile
#check Many.partition
#check Many.expose
#check Many.allGraphs
#check Many.upper
#check Many.sandwich
#check Many.asymptotic
#check Many.limit
#print axioms Palette.forbidden_iff
#print axioms Palette.limit
#print axioms Many.sandwich
#print axioms Many.asymptotic
#print axioms Many.limit

set_option maxHeartbeats 60000000 in
open Lean in
run_cmd do
  let env ← getEnv
  let mut counts : Std.HashMap Name Nat := {}
  let mut todo : Array Name := #[]
  for (decl, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? decl then
      let mod := env.header.moduleNames[idx.toNat]!
      if mod.getRoot == `Many then
        todo := todo.push decl
        if ci matches .thmInfo _ then
          counts := counts.insert mod (counts.getD mod 0 + 1)
  unless counts.size = 17 do
    throwError m!"Expected 17 modules with theorems, found {counts.size}."
  let total := todo.size
  let mut seen : NameSet := {}
  let kernel := env.checked.get
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some info := kernel.find? c | throwError m!"Missing declaration {c}"
    if info matches .axiomInfo _ then
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains c do
        throwError m!"Disallowed dependency {c}"
    for n in info.getUsedConstantsAsSet do
      if !seen.contains n then todo := todo.push n
  logInfo m!"Transitive closure contains {seen.size} declarations."
  let proofs := counts.toList.foldl (fun n p => n + p.2) 0
  logInfo m!"Passed all {total} local declarations, including {proofs} theorem declarations in {counts.size} modules."
