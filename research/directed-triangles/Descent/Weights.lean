import Descent.Shift

/-! The column equations force all row weights to agree. The argument
uses only the set identities and the propagation result. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {T : Finset V} {r : V → V → Prop}
  {x p : V} {q : V → ℤ}

def EvenColumns (r : V → V → Prop) (T : Finset V) (q : V → ℤ) : Prop :=
  ∀ z ∈ T, ∑ u ∈ leftRows r T z, q u = ∑ u ∈ absent r T z, q u

namespace Wheel
variable (h : Wheel r T)
include h

theorem same_mass (hq : EvenColumns r T q) (hx : x ∈ T) :
    ∑ u ∈ rightRows r T x, q u = ∑ u ∈ leftRows r T x, q u := by
  obtain ⟨p,hp⟩ := h.source hx
  rw [← h.second_shift hx hp,← hq p (mem_left.mp hp.1).1,h.first_shift hx hp,← hq x hx]

theorem same_weight (hq : EvenColumns r T q) (hx : x ∈ T)
    (hp : First r (leftRows r T x) p) : q p = q x := by
  classical
  have he := h.same_mass hq (mem_left.mp hp.1).1
  rw [h.exchange hx hp,h.first_shift hx hp,← hq x hx,
    sum_insert (by simp [h.hr.loopless]),sum_erase_eq_sub hp.1] at he
  omega

theorem uniform (hq : EvenColumns r T q) {u : V} (hx : x ∈ T) (hu : u ∈ T) :
    q x = q u := by
  refine h.constant q ?_ hx hu
  intro a ha b hb
  obtain ⟨i,hi⟩ := h.source ha
  have hit := (mem_left.mp hi.1).1
  obtain ⟨j,hj⟩ := h.source hit
  have hjt := (mem_left.mp hj.1).1
  have he : leftRows r T j = rightRows r T a := by
    rw [h.first_shift hit hj,h.second_shift ha hi]
  have hb' : First r (leftRows r T j) b := he.symm ▸ hb
  rw [h.same_weight hq hjt hb',h.same_weight hq hit hj,h.same_weight hq ha hi]

end Wheel
end
end Triangle
