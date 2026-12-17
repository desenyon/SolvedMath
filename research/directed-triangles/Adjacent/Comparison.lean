import Adjacent.Dual

/-! Apply the weighted theorem on the reversed graph, using weights
restricted to a chosen subset. Compare a returned column with a signed
test on the complementary rows. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {S U : Finset V} {q : V → ℤ}

structure Charges (r : V → V → Prop) (S : Finset V) (q : V → ℤ) : Prop where
  balanced : Balanced r S
  pos : ∀ u ∈ S, 0 < q u
  zero : ∀ w, ∑ u ∈ S, q u * score r u w = 0

theorem charged_rows (h : Balanced r S) : ∃ T ⊆ S, ∃ p, Charges r T p := by
  obtain ⟨T,hT,hb,hs⟩ := minimal_rows h
  have empty (w : V → ℤ) : Vanishes r ∅ w := by simp [Vanishes]
  obtain ⟨p,hp,hp'⟩ := dependence (r := r) T hb.nonempty ∅
    (fun w _ hw => hb.equal w hw) (fun x hx => by
      obtain ⟨b,hb⟩ := hs x hx
      exact ⟨b,empty b,hb⟩)
  exact ⟨T,hT,p,hb,hp,fun w => hp' w (empty w)⟩

theorem Charges.column (h : Charges r S q) (a : V) :
    ∑ u ∈ S, q u * entry r u a = 0 := by
  simpa only [score_atom,one_mul] using h.zero (atom a 1)

theorem reverse_witness (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hne : U.Nonempty) (hq : ∀ u ∈ U, 0 < q u) :
    ∃ a ∈ U, ∑ u ∈ U, q u * entry r u a ≤ 0 := by
  classical
  let w : V → ℕ := fun u => if u ∈ U then (q u).toNat else 0
  obtain ⟨v,hv⟩ := hne
  have hw : 0 < w v := by simp [w,hv,hq v hv]
  obtain ⟨a,ha,hcmp⟩ := weighted (reverse_oriented hr) (reverse_free ht) w ⟨v,hw⟩
  have hau : a ∈ U := by by_contra h; simp [w,h] at ha
  refine ⟨a,hau,?_⟩
  have hcast (u : V) : (w u : ℤ) = if u ∈ U then q u else 0 := by
    by_cases hu : u ∈ U
    · simp [w,hu,(hq u hu).le]
    simp [w,hu]
  have hm (u : V) : mark r u a =
      if u ∈ firstNeighbors (fun x y => r y x) a then (1 : ℤ) else 0 := by simp [mark]
  have hb (u : V) : blank r u a =
      if u ∈ neutral (fun x y => r y x) a then (1 : ℤ) else 0 := by
    simp [blank,mem_neutral,ne_comm,and_comm]
  have hsum (L : Finset V) : (∑ u ∈ U, q u * (if u ∈ L then (1 : ℤ) else 0)) =
      ((∑ u ∈ L, w u : ℕ) : ℤ) := by
    simp only [Nat.cast_sum,hcast,mul_ite,mul_one,mul_zero,← sum_filter]
    have e₁ : U.filter (fun u => u ∈ L) = U ∩ L := by ext; simp
    have e₂ : L.filter (fun u => u ∈ U) = U ∩ L := by ext; simp [and_comm]
    rw [e₁,e₂]
  simp only [entry,mul_sub,sum_sub_distrib,hm,hb,hsum]
  exact sub_nonpos.mpr (Int.ofNat_le.mpr hcmp)

def CompareAt (r : V → V → Prop) (S U : Finset V) (a : V) (w : V → ℤ) :=
  (∀ u ∈ U, 0 ≤ score r u w) ∧
    ∀ u ∈ S, u ∉ U → entry r u a ≤ score r u w

theorem Charges.compare (h : Charges r S q) (hs : U ⊆ S) {a : V}
    (ha : (∑ u ∈ U, q u * entry r u a) ≤ 0) {w : V → ℤ} (hw : CompareAt r S U a w) :
    Vanishes r U w ∧ ∀ u ∈ S, u ∉ U → score r u w = entry r u a := by
  classical
  let t := fun u => if u ∈ U then (0 : ℤ) else entry r u a
  have hle (u : V) (hu : u ∈ S) : t u ≤ score r u w := by
    unfold t
    split
    · exact hw.1 u (by assumption)
    exact hw.2 u hu (by assumption)
  have htotal : 0 ≤ ∑ u ∈ S, q u * t u := by
    have hh := sum_sdiff hs (f := fun u => q u * entry r u a)
    rw [h.column] at hh
    have e : S.filter (fun i => i ∉ U) = S \ U := by ext; simp
    simp only [t,mul_ite,mul_zero]
    have hg : (∑ u ∈ S, if u ∈ U then (0 : ℤ) else q u * entry r u a) =
        ∑ u ∈ S \ U, q u * entry r u a := by rw [← e,sum_filter]; simp
    rw [hg]
    omega
  have he (u : V) (hu : u ∈ S) : score r u w = t u := by
    by_contra hn
    have hlt : t u < score r u w := lt_of_le_of_ne (hle u hu) (Ne.symm hn)
    have hh := sum_lt_sum (s := S) (f := fun v => q v * t v)
      (g := fun v => q v * score r v w)
      (fun v hv => mul_le_mul_of_nonneg_left (hle v hv) (h.pos v hv).le)
      ⟨u,hu,mul_lt_mul_of_pos_left hlt (h.pos u hu)⟩
    rw [h.zero] at hh
    omega
  exact ⟨fun u hu => by rw [he u (hs hu)]; simp [t,hu],
    fun u hu hno => by rw [he u hu]; simp [t,hno]⟩

end
end Triangle
