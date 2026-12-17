import ExceptionCase.Growth

/-! A finite substitute for taking a positive left null vector.
Use all integer tests and retain an inclusion-minimal family of rows.
A nonnegative score on these rows vanishes on every one of them. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {T : Finset V}

def Tests (r : V → V → Prop) (T : Finset V) : Prop :=
  ∀ w : V → ℤ, ∃ v ∈ T, score r v w ≤ 0

structure Balanced (r : V → V → Prop) (T : Finset V) : Prop where
  nonempty : T.Nonempty
  equal : ∀ w : V → ℤ, (∀ v ∈ T, 0 ≤ score r v w) → ∀ v ∈ T, score r v w = 0

theorem score_scale (r : V → V → Prop) (v : V) (m : ℤ) (w : V → ℤ) :
    score r v (fun x => m * w x) = m * score r v w := by
  simp only [score,← mul_sum,mul_sub]

theorem balanced_exists [Nonempty V] (hr : IsOriented r) (ht : ¬HasTriangle r)
    (b : V → ℤ) (hb : ∀ v, 0 < b v) (hmarg : ∀ v, 0 ≤ score r v b) :
    ∃ T, Balanced r T ∧ ∀ v ∈ T, score r v b = 0 := by
  classical
  let C := univ.filter (Tests r)
  have hall : Tests r univ := by
    intro w
    obtain ⟨v,_,hm⟩ := exists_min_image univ w univ_nonempty
    let k := (1 - w v).toNat
    let u : V → ℕ := fun x => (w x + k * b x).toNat
    have hu (x : V) : 0 < w x + k * b x := by
      have := hm x (mem_univ x)
      have hh := Int.mul_le_mul_of_nonneg_left (show 1 ≤ b x from hb x)
        (Int.natCast_nonneg k)
      dsimp [k] at *
      omega
    obtain ⟨y,_,hy⟩ := weighted hr ht u ⟨v,by have := hu v; unfold u; omega⟩
    have hcast (x : V) : (u x : ℤ) = w x + k * b x := Int.toNat_of_nonneg (hu x).le
    have h := Int.ofNat_le.mpr hy
    simp only [Nat.cast_sum,hcast,sum_add_distrib,← mul_sum] at h
    have hh := Int.mul_nonneg (Int.natCast_nonneg k) (hmarg y)
    unfold score at hh
    rw [mul_sub] at hh
    exact ⟨y,mem_univ _,by unfold score; omega⟩
  obtain ⟨T,hT,hmin⟩ := exists_min_image C Finset.card
    ⟨univ,mem_filter.mpr ⟨mem_univ _,hall⟩⟩
  have htest := (mem_filter.mp hT).2
  obtain ⟨v,hv,_⟩ := htest b
  have hne : T.Nonempty := ⟨v,hv⟩
  have hbal : Balanced r T := by
    refine ⟨hne,?_⟩
    intro a ha x hx
    let S := T.filter (fun u => score r u a = 0)
    have hs : Tests r S := by
      intro w
      obtain ⟨p,_,hp⟩ := exists_min_image T (fun u => score r u w) hne
      let m := max 1 (1 - score r p w)
      obtain ⟨u,hu,htest'⟩ := htest (w + fun v => m * a v)
      rw [score_add,score_scale] at htest'
      have hl := hp u hu
      have hn := ha u hu
      have he : score r u a = 0 := by
        by_contra hno
        have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ score r u a by omega)
          (show 0 ≤ m by unfold m;omega)
        unfold m at *
        omega
      rw [he,mul_zero,add_zero] at htest'
      exact ⟨u,mem_filter.mpr ⟨hu,he⟩,htest'⟩
    have heq := eq_of_subset_of_card_le (show S ⊆ T from filter_subset _ _)
      (hmin S (mem_filter.mpr ⟨mem_univ _,hs⟩))
    exact (mem_filter.mp (show x ∈ S by rw [heq];exact hx)).2
  exact ⟨T,hbal,hbal.equal b (fun v _ => hmarg v)⟩

theorem entry_limits (r : V → V → Prop) (v z : V) :
    -1 ≤ entry r v z ∧ entry r v z ≤ 1 := by
  have := bounds r v z
  unfold entry
  omega

theorem entry_one {v z : V} : entry r v z = 1 ↔ r v z := by
  have := bounds r v z
  rw [← marked (r := r) (a := v) (x := z)]
  unfold entry
  omega

theorem entry_minus {v z : V} : entry r v z = -1 ↔ z ∈ neutral r v := by
  have := bounds r v z
  have h : blank r v z = 1 ↔ z ∈ neutral r v := by simp [blank]
  rw [← h]
  unfold entry
  omega

theorem Balanced.cover (h : Balanced r T) (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hc : Irreducible r) (ho : ∀ u, 0 < (firstNeighbors r u).card) :
    ∀ x, ∃ v ∈ T, r v x := by
  classical
  let U := OAI.SeymourSecondNeighborhood.image r T
  obtain ⟨v,hv⟩ := h.nonempty
  obtain ⟨x,hx⟩ := card_pos.mp (ho v)
  have hne : U.Nonempty := ⟨x,firstNeighbors_subset_image hv hx⟩
  have hcl : ClosedOut r U := by
    intro a b ha hab
    obtain ⟨u,hu,hua⟩ := OAI.SeymourSecondNeighborhood.mem_image.mp ha
    by_contra hb
    have hnn (w : V) (hw : w ∈ T) : 0 ≤ score r w (atom b (-1)) := by
      have hh : ¬ r w b := fun hwb => hb (OAI.SeymourSecondNeighborhood.mem_image.mpr ⟨w,hw,hwb⟩)
      have := entry_limits r w b
      rw [← entry_one (r := r) (v := w) (z := b)] at hh
      rw [score_atom]
      omega
    have hz := h.equal _ hnn u hu
    rcases two_steps hr ht hua hab with h'|h'
    · exact hb (OAI.SeymourSecondNeighborhood.mem_image.mpr ⟨u,hu,h'⟩)
    rw [score_atom,entry_minus.mpr h'] at hz
    omega
  exact fun x => OAI.SeymourSecondNeighborhood.mem_image.mp
    (show x ∈ U by rw [hc _ hne hcl]; exact mem_univ _)

end
end Triangle
