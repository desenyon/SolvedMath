import OneTrace

/-! With a common law on the smaller table, a deficit can be
normalized to unit cost at the duplicated row. -/
open Finset
namespace Frankl.Twins
noncomputable section
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {j : X} {q : V → ℝ}

def UnitCost (r : X → Finset V) (j : X) : Prop :=
  ∃ g, Mass r g ∧ 1 ≤ g j ∧
    (∀ y ∈ r j, score r g y < -1) ∧ ∀ y ∈ ground r, y ∉ r j → score r g y < 1

theorem normalize (t : Table r) (c : Common r q) : Deficit r j ↔ UnitCost r j := by
  constructor
  · rintro ⟨g,e,m,he,h,k⟩
    have ep : 0 < e := by
      rcases he.eq_or_lt with a|a
      · obtain ⟨y,hy,l⟩ := c.toLaw.pick _ (c.safe g m) t
        exact False.elim ((show score r g y < 0 by simpa [← a] using k y hy).not_ge l)
      exact a
    let f i := g i / e
    have p : Mass r f := ⟨fun i => div_nonneg (m.pos i) he,fun _ _ ab =>
      div_le_div_of_nonneg_right (m.inc ab) he⟩
    have z (y : V) : score r f y = score r g y / e := by
      simp only [score,f,div_mul_eq_mul_div]
      simp only [div_eq_mul_inv,← sum_mul]
    refine ⟨f,p,(one_le_div ep).mpr h,?_,?_⟩
    · intro y hy
      have d := k y (row_sub r j hy)
      simp [sign,hy] at d
      rw [z,div_lt_iff₀ ep]
      linarith only [d]
    intro y hy n
    have d := k y hy
    simp [sign,n] at d
    rw [z,div_lt_iff₀ ep]
    linarith only [d]
  rintro ⟨g,m,h,b,a⟩
  refine ⟨g,1,m,zero_le_one,h,?_⟩
  intro y hy
  by_cases v : y ∈ r j
  · simp [sign,v]
    linarith only [b y v]
  simp [sign,v]
  linarith only [a y hy v]

theorem no_unit_top (t : Table r) (c : Common r q) (h : r j = ground r) :
    ¬ Deficit r j := by
  rw [normalize t c]
  rintro ⟨g,m,_,a,_⟩
  obtain ⟨y,hy,l⟩ := c.toLaw.pick _ (c.safe g m) t
  have e := a y (h.symm ▸ hy)
  linarith only [l,e]
end
end Frankl.Twins
