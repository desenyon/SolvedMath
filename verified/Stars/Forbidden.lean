import Stars.Recurrence

/-! Relate the incidence test to a literal copy of the forbidden star. -/
noncomputable section
namespace Stars.Host
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (G : Host V E)

/-- A center and three distinct leaves joined to that center by edges
of one color. Further edges between leaves are unrestricted. -/
def monochromatic (x : E → Bool) : Prop :=
  ∃ (i : V) (c : Bool) (L : Finset V), L.card = 3 ∧ i ∉ L ∧
    ∀ j ∈ L, ∃ e, G.links e i j ∧ x e = c

def leaves (x : E → Bool) (i : V) (c : Bool) :=
  ((G.inc univ i).filter fun e => x e = c).image (G.other i)

omit [Fintype V] in
lemma leaves_card (x i c) :
    (G.leaves x i c).card = ((G.inc univ i).filter fun e => x e = c).card := by
  apply card_image_of_injOn
  intro e he f hf h
  apply G.simple
  rw [G.ends _ i e (mem_filter.mp he).1,G.ends _ i f (mem_filter.mp hf).1,h]

omit [Fintype V] in
lemma mem_leaves (x i c j) : j ∈ G.leaves x i c ↔ ∃ e, G.links e i j ∧ x e = c := by
  constructor
  · intro h
    obtain ⟨e,he,hj⟩ := mem_image.mp h
    obtain ⟨t,hx⟩ := mem_filter.mp he
    rcases (mem_filter.mp t).2 with rfl|rfl
    · exact ⟨e,Or.inl ⟨rfl,by simpa [other] using hj⟩,hx⟩
    · exact ⟨e,Or.inr ⟨by simpa [other,(G.loopless e).symm] using hj,rfl⟩,hx⟩
  · rintro ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩,hx⟩
    · exact mem_image.mpr ⟨e,by simp [inc,hx],by simp [other]⟩
    · exact mem_image.mpr ⟨e,by simp [inc,hx],by simp [other,(G.loopless e).symm]⟩

theorem forbidden_iff (x : E → Bool) : G.valid univ x ↔ ¬G.monochromatic x := by
  constructor
  · rintro h ⟨i,c,L,three,_,p⟩
    have t := card_le_card (show L ⊆ G.leaves x i c from
      fun j hj => (G.mem_leaves x i c j).mpr (p j hj))
    have a := h i (mem_univ _)
    rw [G.leaves_card,three] at t
    unfold good at a
    cases c <;> omega
  · intro h i _
    have small (c : Bool) : ((G.inc univ i).filter fun e => x e = c).card ≤ 2 := by
      rw [← G.leaves_card]
      by_contra! large
      obtain ⟨L,sub,three⟩ := exists_subset_card_eq
        (show 3 ≤ (G.leaves x i c).card from large)
      apply h
      refine ⟨i,c,L,three,?_,fun j hj => (G.mem_leaves x i c j).mp (sub hj)⟩
      intro k
      obtain ⟨e,p,_⟩ := (G.mem_leaves x i c i).mp (sub k)
      exact G.no_loop univ i ((G.adjacent i i).mpr ⟨e,p⟩)
    exact ⟨small true,small false⟩

variable [DecidableEq E]
theorem stability_original :
    (G.count:ℝ) ≤ (102:ℝ)^((Fintype.card V:ℝ)/6) *
        ((2499:ℝ)/2500)^G.exceptions.card := by
  apply le_of_pow_le_pow_left₀ (by decide : (6:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,← Real.rpow_mul_natCast (by norm_num),show (Fintype.card V:ℝ)/6 * (↑(6:ℕ):ℝ) =
    Fintype.card V by norm_num,Real.rpow_natCast,← pow_mul,Nat.mul_comm G.exceptions.card,pow_mul]
  exact G.stability.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ decay_pos.le (by norm_num [decay]) _) (by positivity))

end Stars.Host
