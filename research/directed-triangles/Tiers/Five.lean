import Tiers.Core

/-! A transitive triple cannot lie in a balanced support of order
at most five. The two extra predecessors must have equal weight, and
the equations at the middle and last vertices then force a deficit
at the first of those predecessors. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop}
  {S : Finset V} {q : V → ℤ}

private theorem nonpositive_multiple {P A k : ℤ}
    (hp : 0 < P) (ha : 0 < A) (he : A + P * k = 0) : P ≤ A := by
  have hn : k ≤ -1 := by
    by_contra h
    have := mul_nonneg hp.le (show 0 ≤ k by omega)
    omega
  have := mul_le_mul_of_nonneg_left hn hp.le
  rw [mul_neg_one] at this
  omega

theorem six_of_shortcut (hr : IsOriented r) (ht : ¬HasTriangle r)
    (h : Charges r S q) (hc : ∀ v, ∃ u ∈ S, r u v) (hs : HasShortcut r S) :
    6 ≤ S.card := by
  classical
  by_contra hsmall
  obtain ⟨a,ha,b,hb,c,hc',hab,hbc,hac⟩ := hs
  obtain ⟨p,hp,hpa⟩ := hc a
  obtain ⟨t,ht',htp⟩ := hc p
  have h₁ := different hr hab
  have h₂ := different hr hac
  have h₃ := different hr hbc
  have h₄ := different hr hpa
  have h₅ := apart hr hpa hab
  have h₆ := apart hr hpa hac
  have h₇ := different hr htp
  have h₈ := apart hr htp hpa
  have h₉ : t ≠ b := by rintro rfl;exact ht ⟨t,p,a,htp,hpa,hab⟩
  have h₁₀ : t ≠ c := by rintro rfl;exact ht ⟨t,p,a,htp,hpa,hac⟩
  have he : S = {t,p,a,b,c} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset ht' (insert_subset hp (insert_subset ha
        (insert_subset hb (singleton_subset_iff.mpr hc'))))
    simp [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀]
    omega
  have col (v : V) := h.column v
  simp only [he,sum_insert,mem_insert,mem_singleton,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,
    or_self,not_false_eq_true,sum_singleton] at col
  have haq := h.pos a ha
  have hbq := h.pos b hb
  have hcq := h.pos c hc'
  have hpq := h.pos p hp
  have htq := h.pos t ht'
  have hcol := col a
  rw [entry_one.mpr hpa,entry_diag hr,entry_rev hr hab,entry_rev hr hac] at hcol
  simp only [mul_one,mul_zero,add_zero] at hcol
  have hta : entry r t a = -1 := by
    have := entry_limits r t a
    by_contra hn
    have := mul_nonneg htq.le (show 0 ≤ entry r t a by omega)
    omega
  rw [hta,mul_neg_one] at hcol
  have htq' : q t = q p := by omega
  have hmid := col b
  rw [entry_one.mpr hab,entry_diag hr,entry_rev hr hbc,htq'] at hmid
  simp only [mul_zero,mul_one,add_zero] at hmid
  have hle := nonpositive_multiple (k := entry r t b + entry r p b)
    hpq haq (by rw [mul_add];omega)
  have hend := col c
  rw [entry_one.mpr hac,entry_one.mpr hbc,entry_diag hr,htq'] at hend
  simp only [mul_zero,mul_one,add_zero] at hend
  have htc : entry r t c = -1 := by
    have := entry_limits r t c
    by_contra hn
    have := mul_nonneg hpq.le (show 0 ≤ entry r t c by omega)
    have hh := mul_le_mul_of_nonneg_left (entry_limits r p c).1 hpq.le
    rw [mul_neg_one] at hh
    omega
  have hle' : q b ≤ q a := by
    have hh := mul_le_mul_of_nonneg_left (entry_limits r p c).1 hpq.le
    rw [mul_neg_one] at hh
    rw [htc,mul_neg_one] at hend
    omega
  have rev (u : V) (hu : entry r t u = -1) : entry r u t = -1 := by
    obtain ⟨hne,h₁,h₂⟩ := mem_neutral.mp (entry_minus.mp hu)
    exact entry_minus.mpr (mem_neutral.mpr ⟨hne.symm,h₂,h₁⟩)
  have hf := col t
  rw [entry_diag hr,entry_rev hr htp,rev a hta,rev c htc] at hf
  simp only [mul_zero,mul_neg_one,zero_add] at hf
  have hh := mul_le_mul_of_nonneg_left (entry_limits r b t).2 hbq.le
  rw [mul_one] at hh
  omega

end
end Triangle
