import Minimum
/-! A decrease must straddle the half-frequency cut of every common law.
The increasing majorant is taken only over rows of negative score. -/
open Finset
namespace Frankl
noncomputable section
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {p : V → ℝ}

def value (r : X → Finset V) (p : V → ℝ) (i : X) : ℝ :=
  ∑ y ∈ ground r, p y * (sign y (r i):ℝ)

theorem Common.expand (c : Common r p) (u) (m : Mass r u) :
    0 ≤ ∑ i, u i * value r p i := by
  have h := c.safe u m
  unfold score at h
  simp only [mul_sum] at h
  rw [sum_comm] at h
  simpa only [value,mul_sum,mul_left_comm (p _) (u _)] using h

theorem Common.cross (c : Common r p) (u : X → ℝ) (pos : ∀ i, 0 ≤ u i)
    (bad : ∀ y ∈ ground r, score r u y < 0) (t : Table r) :
    ∃ i j, r i ⊂ r j ∧ value r p i < 0 ∧ 0 < value r p j ∧ u j < u i := by
  classical
  let v := value r p
  have h : (∑ i, u i * v i) < 0 := by
    apply lt_of_not_ge
    intro hn
    have h' : 0 ≤ ∑ y ∈ ground r, p y * score r u y := by
      unfold score
      simp only [mul_sum]
      rw [sum_comm]
      simpa only [v,value,mul_sum,mul_left_comm (p _) (u _)] using hn
    obtain ⟨y,hy,win⟩ := c.toLaw.pick _ h' t
    exact (bad y hy).not_ge win
  by_contra! no
  let L (j : X) := univ.filter fun i => r i ⊆ r j
  have here j : j ∈ L j := mem_filter.mpr ⟨mem_univ _,Subset.refl _⟩
  have ne j : (L j).Nonempty := ⟨j,here j⟩
  let g i := if v i < 0 then u i else 0
  let z j := (L j).sup' (ne j) g
  have lb j : g j ≤ z j := le_sup' g (here j)
  have m : Mass r z := by
    constructor
    · intro j
      apply le_trans _ (lb j)
      unfold g
      split
      · exact pos j
      exact le_rfl
    intro j k e
    exact sup'_le _ _ fun i hi =>
      le_sup' g (show i ∈ L k from mem_filter.mpr
        ⟨mem_univ _,((mem_filter.mp hi).2.trans e)⟩)
  have cmp i : z i * v i ≤ u i * v i := by
    rcases lt_trichotomy (v i) 0 with hl|hz|hr
    · exact mul_le_mul_of_nonpos_right (by simpa [g,hl] using lb i) hl.le
    · simp [hz]
    apply mul_le_mul_of_nonneg_right _ hr.le
    apply sup'_le
    intro j hj
    unfold g
    split
    next l =>
      have sub : r j ⊆ r i := (mem_filter.mp hj).2
      have ne : ¬r i ⊆ r j := by
        intro back
        have eq := t.inj (Subset.antisymm sub back)
        exact hr.not_ge (eq ▸ l.le)
      exact no j i ⟨sub,ne⟩ l hr
    exact pos _
  exact h.not_ge ((c.expand z m).trans (sum_le_sum (fun i _ => cmp i)))
end
end Frankl
