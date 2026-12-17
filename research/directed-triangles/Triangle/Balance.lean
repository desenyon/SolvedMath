import Triangle.Cycle
/-! A linear combination of point weights balances the four cycle rows. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {a b c e : V}

def score (r : V → V → Prop) (v : V) (w : V → ℤ) : ℤ :=
  (∑ x ∈ firstNeighbors r v, w x) - ∑ x ∈ neutral r v, w x

/-- Shifting all weights by the same constant has no effect on tight vertices. -/
theorem signed_witness [Nonempty V] (hr : IsOriented r) (ht : ¬ HasTriangle r)
    (hb : ∀ v, (neutral r v).card ≤ (firstNeighbors r v).card)
    (w : V → ℤ) : ∃ v, Tight r v ∧ score r v w ≤ 0 := by
  classical
  obtain ⟨p, _, hmin⟩ := exists_min_image univ w univ_nonempty
  let u := fun x => (w x - w p).toNat
  have hu (s : Finset V) :
      ((∑ x ∈ s, u x : ℕ) : ℤ) = (∑ x ∈ s, w x) - s.card * w p := by
    have h (x : V) : (u x : ℤ) = w x - w p := Int.toNat_of_nonneg
      (sub_nonneg.mpr (hmin x (mem_univ _)))
    simp [Nat.cast_sum, h, sum_sub_distrib]
  obtain ⟨v, _, _, hv, hh⟩ := refine_support hb (supports_univ hr ht) u
  have h' := Int.ofNat_le.mpr hh
  change ((∑ x ∈ firstNeighbors r v, u x : ℕ) : ℤ) ≤ ((∑ x ∈ neutral r v, u x : ℕ) : ℤ) at h'
  unfold Tight at hv
  rw [hu, hu, hv] at h'
  exact ⟨v,hv, sub_nonpos.mpr (by omega)⟩

open scoped Classical in
def mark (r : V → V → Prop) (v x : V) : ℤ := if r v x then 1 else 0

open scoped Classical in
def blank (r : V → V → Prop) (v x : V) : ℤ := if x ∈ neutral r v then 1 else 0

def entry (r : V → V → Prop) (v x : V) := mark r v x - blank r v x

open scoped Classical in
def atom (x : V) (n : ℤ) (y : V) := if x = y then n else 0

theorem score_atom (r : V → V → Prop) (v x : V) (n : ℤ) :
    score r v (atom x n) = n * entry r v x := by
  classical
  simp [score,atom,entry,mark,blank,mul_sub,mul_ite]

theorem score_add (r : V → V → Prop) (v : V) (w u : V → ℤ) :
    score r v (w+u) = score r v w + score r v u := by
  simp only [score,Pi.add_apply,sum_add_distrib]
  omega

theorem Cycle.entries (h : Cycle r a b c e) (hr : IsOriented r) (ht : ¬ HasTriangle r) :
    entry r a a = 0 ∧ entry r a b = 1 ∧ entry r a c = -1 ∧ entry r a e = 0 := by
  have k := mem_neutral.mp (h.diagonal hr ht)
  simp [entry, mark, blank, hr.loopless, h.ab, k.1, k.2.1, k.2.2, h.ea, hr.asymmetric h.ea]

/-- If the four cycle rows are the only tight rows, their sum vanishes
on every column. The coefficients at a,b,c,e cancel successive differences. -/
theorem balances [Nonempty V] (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hb : ∀ v, (neutral r v).card ≤ (firstNeighbors r v).card)
    (h : Cycle r a b c e)
    (hall : ∀ v, Tight r v → v = a ∨ v = b ∨ v = c ∨ v = e) (x : V) :
    mark r a x + mark r b x + mark r c x + mark r e x =
    blank r a x + blank r b x + blank r c x + blank r e x := by
  have hh (n : ℤ) : n * entry r a x + n * entry r b x +
      n * entry r c x + n * entry r e x ≤ 0 := by
    let m := n * entry r a x + n * entry r b x + n * entry r c x + n * entry r e x
    let E := m - 4 * (n * entry r c x)
    let C := E + m - 4 * (n * entry r b x)
    let B := C + m - 4 * (n * entry r a x)
    let w := atom x (4*n) + atom b B + atom c C + atom e E
    obtain ⟨v, hv, hw⟩ := signed_witness hr ht hb w
    obtain ⟨aa,ab,ac,ae⟩ := h.entries hr ht
    obtain ⟨bb,bc,be,ba⟩ := h.rotate.entries hr ht
    obtain ⟨cc,ce,ca,cb⟩ := h.rotate.rotate.entries hr ht
    obtain ⟨ee,ea,eb,ec⟩ := h.rotate.rotate.rotate.entries hr ht
    rcases hall v hv with he | he | he | he <;> subst v <;>
      simp only [w,score_add,score_atom,ab,ac,ae,bb,bc,be,cc,ce,cb,ee,eb,ec,
        mul_zero,mul_one,mul_neg,mul_assoc] at hw <;>
      dsimp only [B,C,E,m] at hw <;> omega
  have h₁ := hh 1
  have h₂ := hh (-1)
  simp only [one_mul,neg_mul,entry] at h₁ h₂
  omega

end
end Triangle
