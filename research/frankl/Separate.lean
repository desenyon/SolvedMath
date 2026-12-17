import Mass

/-! A two-coordinate extension step over a cone of tests.
The cone may contain no boundary points. -/
namespace Frankl
noncomputable section
variable {W : Type} {C : W → Prop} {f g : W → ℝ}

def Combine (C : W → Prop) (f g : W → ℝ) : Prop :=
  ∀ u v, C u → C v → ∀ a b : ℝ, 0 < a → 0 < b →
    ∃ w, C w ∧ f w = a*f u + b*f v ∧ g w = a*g u + b*g v

theorem at_zero (mix : Combine C f g)
    (good : ∀ v, C v → f v < 0 → 0 ≤ g v)
    (loss : ∃ v, C v ∧ f v < 0) (u : W) (hu : C u) (he : f u = 0) :
    0 ≤ g u := by
  by_contra! bad
  obtain ⟨v,hv,e⟩ := loss
  have pos : 0 < g v + 1 := by linarith [good v hv e]
  obtain ⟨w,hw,h,j⟩ := mix u v hu hv (g v+1) (-g u) pos (neg_pos.mpr bad)
  have hd : f w < 0 := by
    rw [h,he,mul_zero,zero_add]
    exact mul_neg_of_pos_of_neg (neg_pos.mpr bad) e
  linarith only [good w hw hd,j,bad]

theorem tilt (mix : Combine C f g)
    (good : ∀ v, C v → f v < 0 → 0 ≤ g v)
    (loss : ∃ v, C v ∧ f v < 0) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ u, C u → 0 ≤ k*f u + g u := by
  let S : Set ℝ := {t | ∃ v, C v ∧ f v < 0 ∧ t = g v / -f v}
  have ne : S.Nonempty := by
    obtain ⟨v,hv,d⟩ := loss
    exact ⟨_,v,hv,d,rfl⟩
  have pos : ∀ t ∈ S, 0 ≤ t := by
    rintro _ ⟨v,hv,d,rfl⟩
    exact div_nonneg (good v hv d) (neg_pos.mpr d).le
  refine ⟨sInf S,le_csInf ne pos,?_⟩
  intro u hu
  rcases lt_trichotomy (f u) 0 with hl|hz|hr
  · have le := csInf_le (show BddBelow S from ⟨0,pos⟩)
      (show g u / -f u ∈ S from ⟨u,hu,hl,rfl⟩)
    linarith only [(le_div_iff₀ (neg_pos.mpr hl)).mp le]
  · rw [hz,mul_zero,zero_add]
    exact at_zero mix good loss u hu hz
  · have lo : -g u / f u ≤ sInf S := by
      apply le_csInf ne
      rintro _ ⟨v,hv,d,rfl⟩
      obtain ⟨w,hw,h,j⟩ := mix u v hu hv (-f v) (f u) (neg_pos.mpr d) hr
      have z := at_zero mix good loss w hw (by rw [h];ring)
      rw [div_le_div_iff₀ hr (neg_pos.mpr d)]
      linarith only [j,z]
    linarith only [(div_le_iff₀ hr).mp lo]

end
end Frankl
