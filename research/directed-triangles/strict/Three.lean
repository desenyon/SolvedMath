import Shortcut

/-! A triple test. Some row has strictly positive sum on any
three columns, so an independent triple has a pair with a common
predecessor. The reversed test gives a common successor. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] {r : V → V → Prop}

theorem Reflects.triple (h : Reflects r) (x y z : V) :
    ∃ u, 0 < coeff r u x + coeff r u y + coeff r u z := by
  classical
  by_contra! hn
  let w := fun v => 1 * atom x 1 v + 1 * atom y 1 v
  let t := fun v => (-1)*w v + (-1)*atom z 1 v
  have H (u : V) : 0 ≤ evalRow r t u := by
    unfold t w
    rw [combine,combine,test,test,test]
    have := hn u
    omega
  have e := h t H x
  simp only [t,w,atom,ite_true] at e
  split_ifs at e <;> omega

theorem Reflects.shared (h : Reflects r) {x y z : V}
    (none : ∀ i, i = x ∨ i = y ∨ i = z → ¬r i x ∧ ¬r i y ∧ ¬r i z) :
    ∃ u, (r u x ∧ r u y) ∨ (r u x ∧ r u z) ∨ (r u y ∧ r u z) := by
  obtain ⟨u,e⟩ := h.triple x y z
  refine ⟨u,?_⟩
  by_cases m : u = x ∨ u = y ∨ u = z
  · obtain ⟨a,b,c⟩ := none u m
    simp only [coeff,missed.mpr a,missed.mpr b,missed.mpr c] at e
    split_ifs at e <;> omega
  push Not at m
  rw [off m.1,off m.2.1,off m.2.2] at e
  unfold mark at e
  split_ifs at e <;> first | omega | tauto

structure Shape (r : V → V → Prop) (T : Finset V) : Prop extends SquarePaths r T where
  all : T = univ
  prime : PrimeSet r T
  shortcut : HasShortcut r T
  out_fork : ¬ OutTournaments r T
  certificate : Reflects r

end
end Triangle.Strict
