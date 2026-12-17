import Descent.Lift

/-! Stiemke's alternative in the integer score setting. A maximum
support of positive dependence must contain every balanced row. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {Z S T : Finset V}

def PositiveSum (r : V → V → Prop) (T : Finset V) :=
  ∃ q : V → ℤ, (∀ x ∈ T, 0 < q x) ∧ ∀ w, ∑ x ∈ T, q x * score r x w = 0

theorem PositiveSum.enlarge [DecidableEq V] (h : PositiveSum r Z) (hne : Z.Nonempty)
    (dis : Disjoint Z S) (q : V → ℤ) (hq : ∀ x ∈ S, 0 < q x)
    (eq : ∀ w, Vanishes r Z w → ∑ x ∈ S, q x * score r x w = 0) :
    PositiveSum r (Z ∪ S) := by
  classical
  obtain ⟨b,hb,hbz⟩ := h
  let F := fun w => ∑ x ∈ S, q x * score r x w
  have lin : Combines F := by
    intro u v a c
    unfold F
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [score_add,score_scale,score_scale]
    ring
  obtain ⟨n,hn,p,hp⟩ := lift_zero Z F lin eq
  obtain ⟨v,hv,hm⟩ := exists_max_image Z p hne
  let k := max 1 (p v+1)
  let f := fun x => k*b x - p x
  let g := fun x => if x ∈ Z then f x else n*q x
  have hz (x) (hx : x ∈ Z) : g x = f x := ite_eq_left hx
  have hs (x) (hx : x ∈ S) : g x = n*q x := ite_eq_right (fun h => disjoint_left.mp dis h hx)
  refine ⟨g,?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with hx|hx
    · rw [hz x hx]
      have := hm x hx
      have hkp : 0 ≤ k := by unfold k;omega
      have hle := Int.mul_le_mul_of_nonneg_left (show 1 ≤ b x from hb x hx) hkp
      unfold f
      unfold k at *
      omega
    rw [hs x hx]
    exact mul_pos hn (hq _ hx)
  intro w
  have h₁ : ∑ x ∈ Z, g x * score r x w = k * (∑ x ∈ Z, b x * score r x w) -
      ∑ x ∈ Z, p x * score r x w := by
    rw [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun x hx => by rw [hz x hx];unfold f;ring
  have h₂ : ∑ x ∈ S, g x * score r x w = n * F w := by
    unfold F
    rw [mul_sum]
    exact sum_congr rfl fun x hx => by rw [hs x hx,mul_assoc]
  rw [sum_union dis,h₁,h₂,hbz,mul_zero,hp,zero_sub,neg_add_cancel]

theorem Balanced.positive (h : Balanced r T) : ∃ q, Charges r T q := by
  classical
  let C := T.powerset.filter (fun U => U.Nonempty ∧ PositiveSum r U)
  have hc : C.Nonempty := by
    obtain ⟨U,hs,q,hq⟩ := charged_rows h
    exact ⟨U,mem_filter.mpr ⟨mem_powerset.mpr hs,hq.balanced.nonempty,q,hq.pos,hq.zero⟩⟩
  obtain ⟨Z,hz,hmax⟩ := exists_max_image C Finset.card hc
  obtain ⟨hs,hn,hp⟩ := mem_filter.mp hz
  have hzt := mem_powerset.mp hs
  by_cases ht : T ⊆ Z
  · rw [Subset.antisymm ht hzt] at h
    obtain ⟨q,hq,he⟩ := hp
    rw [Subset.antisymm ht hzt]
    exact ⟨q,h,hq,he⟩
  obtain ⟨S,hs',hne,dis,q,hq,he⟩ := relative_dependence h ht
  have h' := hp.enlarge hn dis q hq he
  have hh := hmax (Z ∪ S) (mem_filter.mpr
    ⟨mem_powerset.mpr (union_subset hzt hs'),hn.mono subset_union_left,h'⟩)
  rw [card_union_of_disjoint dis] at hh
  have := card_pos.mpr hne
  omega

end
end Triangle
