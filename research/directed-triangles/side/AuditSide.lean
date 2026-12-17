import Successors
import Lean

#print Triangle.TriangleCase
#print Triangle.Strict.Single
#print Triangle.Strict.Five.Chart
#print Triangle.Strict.Five.Problem
#print Triangle.Strict.Five.legal
#print Triangle.Strict.Five.passes
#print Triangle.Strict.Five.Problem.value
#print Triangle.Strict.Five.possible
#print Triangle.Strict.Five.presents
#print Triangle.Strict.Five.face
#print Triangle.Strict.Five.Forbidden
#print Triangle.Strict.SideLimits
#print Triangle.Strict.SideCase
#check Triangle.Strict.Five.Chart.legal_word
#print axioms Triangle.Strict.Five.Chart.legal_word
#check Triangle.Strict.Five.Problem.impossible
#print axioms Triangle.Strict.Five.Problem.impossible
#check Triangle.Strict.Five.Problem.level
#print axioms Triangle.Strict.Five.Problem.level
#check Triangle.Strict.Five.Problem.joint
#print axioms Triangle.Strict.Five.Problem.joint
#check Triangle.Strict.Five.Problem.partialCost
#print axioms Triangle.Strict.Five.Problem.partialCost
#check Triangle.Strict.Five.Problem.sink
#print axioms Triangle.Strict.Five.Problem.sink
#check Triangle.Strict.Five.Problem.merge
#print axioms Triangle.Strict.Five.Problem.merge
#check Triangle.Strict.Five.Problem.splitMerge
#print axioms Triangle.Strict.Five.Problem.splitMerge
#check Triangle.Strict.Five.Problem.passes_filter
#print axioms Triangle.Strict.Five.Problem.passes_filter
#check Triangle.Strict.Five.Problem.relabel
#print axioms Triangle.Strict.Five.Problem.relabel
#check Triangle.Strict.Five.choose_labels
#print axioms Triangle.Strict.Five.choose_labels
#check Triangle.Strict.Five.place
#print axioms Triangle.Strict.Five.place
#check Triangle.Strict.Five.all_faces
#print axioms Triangle.Strict.Five.all_faces
#check Triangle.Strict.Single.not_five
#print axioms Triangle.Strict.Single.not_five
#check Triangle.Strict.Single.six_out
#print axioms Triangle.Strict.Single.six_out
#check Triangle.Strict.Single.six_in
#print axioms Triangle.Strict.Single.six_in
#check Triangle.Strict.Single.fourteen
#print axioms Triangle.Strict.Single.fourteen
#check Triangle.Strict.Packed.through_thirteen
#print axioms Triangle.Strict.Packed.through_thirteen
#check Triangle.Strict.Packed.side_limits
#print axioms Triangle.Strict.Packed.side_limits
#check Triangle.Strict.triangle_iff_side
#print axioms Triangle.Strict.triangle_iff_side
#print axioms Triangle.Strict.Five.reject00
#print axioms Triangle.Strict.Five.reject01
#print axioms Triangle.Strict.Five.reject02
#print axioms Triangle.Strict.Five.reject03
#print axioms Triangle.Strict.Five.reject04
#print axioms Triangle.Strict.Five.reject05
#print axioms Triangle.Strict.Five.reject06
#print axioms Triangle.Strict.Five.reject07
#print axioms Triangle.Strict.Five.reject08
#print axioms Triangle.Strict.Five.reject09
#print axioms Triangle.Strict.Five.reject10
#print axioms Triangle.Strict.Five.reject11
#print axioms Triangle.Strict.Five.reject12
#print axioms Triangle.Strict.Five.reject13
#print axioms Triangle.Strict.Five.reject14
#print axioms Triangle.Strict.Five.reject15
#print axioms Triangle.Strict.Five.reject16
#print axioms Triangle.Strict.Five.reject17
#print axioms Triangle.Strict.Five.reject18
#print axioms Triangle.Strict.Five.reject19
#print axioms Triangle.Strict.Five.reject20
#print axioms Triangle.Strict.Five.reject21
#print axioms Triangle.Strict.Five.reject22
#print axioms Triangle.Strict.Five.reject23
#print axioms Triangle.Strict.Five.reject24
#print axioms Triangle.Strict.Five.reject25
#print axioms Triangle.Strict.Five.reject26
#print axioms Triangle.Strict.Five.reject27
#print axioms Triangle.Strict.Five.reject28
#print axioms Triangle.Strict.Five.reject29
#print axioms Triangle.Strict.Five.reject30
#print axioms Triangle.Strict.Five.reject31
#print axioms Triangle.Strict.Five.reject32
#print axioms Triangle.Strict.Five.reject33
#print axioms Triangle.Strict.Five.reject34
#print axioms Triangle.Strict.Five.reject35
#print axioms Triangle.Strict.Five.reject36
#print axioms Triangle.Strict.Five.reject37
#print axioms Triangle.Strict.Five.reject38
#print axioms Triangle.Strict.Five.reject39
#print axioms Triangle.Strict.Five.reject40
#print axioms Triangle.Strict.Five.reject41
#print axioms Triangle.Strict.Five.reject42
#print axioms Triangle.Strict.Five.reject43
#print axioms Triangle.Strict.Five.reject44
#print axioms Triangle.Strict.Five.reject45
#print axioms Triangle.Strict.Five.reject46
#print axioms Triangle.Strict.Five.reject47
#print axioms Triangle.Strict.Five.reject48
#print axioms Triangle.Strict.Five.reject49
#print axioms Triangle.Strict.Five.reject50
#print axioms Triangle.Strict.Five.reject51
#print axioms Triangle.Strict.Five.reject52
#print axioms Triangle.Strict.Five.reject53
#print axioms Triangle.Strict.Five.reject54
#print axioms Triangle.Strict.Five.reject55
#print axioms Triangle.Strict.Five.reject56
#print axioms Triangle.Strict.Five.reject57
#print axioms Triangle.Strict.Five.reject58
#print axioms Triangle.Strict.Five.reject59
#print axioms Triangle.Strict.Five.reject60
#print axioms Triangle.Strict.Five.reject61
#print axioms Triangle.Strict.Five.reject62
#print axioms Triangle.Strict.Five.reject63
#print axioms Triangle.Strict.Five.reject64
#print axioms Triangle.Strict.Five.reject65
#print axioms Triangle.Strict.Five.reject66
#print axioms Triangle.Strict.Five.reject67
#print axioms Triangle.Strict.Five.reject68
#print axioms Triangle.Strict.Five.reject69
#print axioms Triangle.Strict.Five.reject70
#print axioms Triangle.Strict.Five.reject71
#print axioms Triangle.Strict.Five.reject72
#print axioms Triangle.Strict.Five.reject73
#print axioms Triangle.Strict.Five.reject74
#print axioms Triangle.Strict.Five.reject75
#print axioms Triangle.Strict.Five.reject76
#print axioms Triangle.Strict.Five.reject77
#print axioms Triangle.Strict.Five.reject78
#print axioms Triangle.Strict.Five.reject79
#print axioms Triangle.Strict.Five.reject80
#print axioms Triangle.Strict.Five.reject81
#print axioms Triangle.Strict.Five.covers00
#print axioms Triangle.Strict.Five.covers01
#print axioms Triangle.Strict.Five.covers02
#print axioms Triangle.Strict.Five.covers03
#print axioms Triangle.Strict.Five.covers04
#print axioms Triangle.Strict.Five.covers05
#print axioms Triangle.Strict.Five.covers06
#print axioms Triangle.Strict.Five.covers07
#print axioms Triangle.Strict.Five.covers08
#print axioms Triangle.Strict.Five.covers09
#print axioms Triangle.Strict.Five.covers10
#print axioms Triangle.Strict.Five.covers11

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let scope := #[`Columns,`Chart,`Evaluation,`Constraints,`Branch,`Admissible,`Atlas,`LabelFive,`Group00,`Group01,`Group02,`Group03,`Group04,`Group05,`Group06,`Group07,`Group08,`Group09,`Group10,`Catalog,`SixSide,`Successors]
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
