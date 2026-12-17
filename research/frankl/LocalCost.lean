import TwoFifths
/-! Given a law, only decreases across its strict half cut need paying.
A row exactly on the cut costs nothing. -/
open Finset
namespace Frankl
noncomputable section
variable {V Y : Type} [DecidableEq V] [Fintype Y]
    {s : Y → Finset V} {m e : Y → ℝ} {p : V → ℝ}

structure CutCost (s : Y → Finset V) (m : Y → ℝ) (p : V → ℝ) (e : Y → ℝ) : Prop where
  pos : ∀ i, 0 ≤ e i
  cover : ∀ ⦃i j⦄, s i ⊆ s j → value s p i < 0 → 0 < value s p j →
    m i ≤ m j + e i + e j

theorem CutCost.modify (a : CutCost s m p e) (pos : ∀ i, 0 ≤ m i) :
    ∃ g, Mass s g ∧ (∀ i, value s p i < 0 → m i - e i ≤ g i) ∧
      (∀ i, 0 < value s p i → g i ≤ m i + e i) := by
  let L j := univ.filter fun i => s i ⊆ s j
  have atj j : j ∈ L j := mem_filter.mpr ⟨mem_univ _,Subset.refl _⟩
  have ne j : (L j).Nonempty := ⟨j,atj j⟩
  let z i := if value s p i < 0 then max 0 (m i - e i) else 0
  let g j := (L j).sup' (ne j) z
  have h j : z j ≤ g j := le_sup' z (atj j)
  refine ⟨g,⟨?_,?_⟩,?_,?_⟩
  · intro i
    apply le_trans _ (h i)
    unfold z
    split
    · exact le_max_left _ _
    exact le_rfl
  · intro i j ij
    exact sup'_le _ _ fun k hk => le_sup' z (show k ∈ L j from
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2.trans ij⟩)
  · intro i l
    apply le_trans _ (h i)
    simp [z,l]
  intro j r
  apply sup'_le
  intro i hi
  have n := add_nonneg (pos j) (a.pos j)
  unfold z
  split
  next l =>
    exact max_le n (by linarith only [a.cover (show s i ⊆ s j from (mem_filter.mp hi).2) l r])
  exact n

theorem CutCost.estimate (a : CutCost s m p e) (pos : ∀ i, 0 ≤ m i) (c : Common s p) :
    0 ≤ (∑ y ∈ ground s, p y * score s m y) + ∑ i, e i * |value s p i| := by
  obtain ⟨g,h,l,r⟩ := a.modify pos
  have q (i) : g i * value s p i ≤ m i * value s p i + e i * |value s p i| := by
    rcases lt_trichotomy (value s p i) 0 with neg|zero|pos
    · rw [abs_of_neg neg]
      linarith only [mul_le_mul_of_nonpos_right (l i neg) neg.le]
    · simp [zero]
    rw [abs_of_pos pos]
    linarith only [mul_le_mul_of_nonneg_right (r i pos) pos.le]
  have z := (c.expand _ h).trans (sum_le_sum fun i _ => q i)
  rw [sum_add_distrib] at z
  have eq : (∑ y ∈ ground s, p y * score s m y) = ∑ i, m i * value s p i := by
    simp only [score,value,mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm (p _) (m _)]
  rw [eq]
  exact z

def crossing (s : Y → Finset V) (m : Y → ℝ) (p : V → ℝ) (i j : Y) : Prop :=
  s i ⊆ s j ∧ m j < m i ∧ value s p i < 0 ∧ 0 < value s p j

theorem Allowance.localize (a : Allowance s m e) (p : V → ℝ) (b : Y → ℝ)
    (n : ∀ i, 0 ≤ b i)
    (t : ∀ i j, crossing s m p i j → e i ≤ b i ∧ e j ≤ b j) :
    CutCost s m p b := by
  refine ⟨n,?_⟩
  intro i j ij l r
  rcases lt_or_ge (m j) (m i) with h|h
  · have ⟨d,g⟩ := t i j ⟨ij,h,l,r⟩
    linarith only [a.cover ij,d,g]
  linarith only [h,n i,n j]
end
end Frankl
