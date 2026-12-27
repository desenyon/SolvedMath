module
public import L.Sign
public import L.Travel
public import L.Test
@[expose] public section
noncomputable section
namespace Lag
open Complex Set Finset

namespace Turn
variable {c a : ℝ} (t : Turn c a)
include t

theorem along {σ : ℝ} (hσ : σ^2=1) {f G : ℂ → ℂ}
    (hG : ∀ z, Upper z → HasDerivAt G (f z/z) z)
    (e : ∀ u ∈ Ioo 0 a, ∃ r : ℝ, 0 ≤ r ∧
      f (path c σ u) * ratio (height c u) (reach c u) (foot c σ u) = r) :
    σ * (G (path c σ 0)).im ≤ σ * (G (path c σ a)).im := by
  let g := fun u => σ * (G (path c σ u)).im
  have hc : ContinuousOn g (Icc 0 a) := by
    have h : ContinuousOn (G ∘ path c σ) (Icc 0 a) :=
      fun u hu => (hG _ (t.path_upper σ hσ hu)).continuousAt.comp_continuousWithinAt
        (t.path_ct σ u hu)
    exact continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h)
  have hd (u : ℝ) (hu : u ∈ interior (Icc 0 a)) : ∃ w : ℝ, 0 ≤ w ∧ HasDerivAt g w u := by
    rw [interior_Icc] at hu
    obtain ⟨r,hr,hf⟩ := e u hu
    obtain ⟨A,B,hb,hv⟩ := t.path_deriv σ hσ hu
    have he := t.path_upper σ hσ (Ioo_subset_Icc_self hu)
    have h := (hG _ he).scomp u hv
    rw [smul_eq_mul,←ellipse_first (t.height_pos (Ioo_subset_Icc_self hu))
      (t.foot_eq σ hσ (Ioo_subset_Icc_self hu))] at h
    have heq (w : ℂ) : (path c σ u * ratio (height c u) (reach c u) (foot c σ u) * w) *
        (f (path c σ u)/path c σ u) = ↑r * w := by
      rw [←hf]
      have := he.ne
      field_simp
    rw [←show path c σ u = site (height c u) (reach c u) (foot c σ u) from rfl,heq] at h
    have hv' := (imCLM.hasFDerivAt.comp_hasDerivAt u h).const_mul σ
    refine ⟨_,?_,hv'⟩
    change 0 ≤ σ * ((r:ℂ)*(A+B*I)).im
    simpa [mul_assoc,mul_left_comm,mul_comm] using mul_nonneg hr hb.le
  exact monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    (fun u hu => by obtain ⟨w,_,h⟩ := hd u hu; exact h.differentiableAt.differentiableWithinAt)
    (fun u hu => by obtain ⟨w,hw,h⟩ := hd u hu; rw [h.deriv];exact hw)
    (left_mem_Icc.mpr t.pos.le) (right_mem_Icc.mpr t.pos.le) t.pos.le

theorem good : Admissible (drift (2*c)) := by
  intro s p hp
  obtain ⟨G,hG,hend⟩ := jump_series (2*c) s p
  have ht (σ : ℝ) (hσ : σ^2=1) :=
    t.along hσ hG (fun _ hu => t.ellipse_sign hu
      (t.foot_eq σ hσ (Ioo_subset_Icc_self hu)) s p hp)
  have hx := ht 1 (by norm_num)
  have hy := ht (-1) (by norm_num)
  have hc : path c 1 a = path c (-1) a := by simp [path,foot,t.reach_end]
  rw [hc] at hx
  have hu := root_large (t.height_pos (left_mem_Icc.mpr t.pos.le))
  let x := (√(1+height c 0^2)-1)/2
  let y := (-(√(1+height c 0^2))-1)/2
  have he := hend x y (by unfold x;linarith) (by unfold y;linarith)
  have h₁ : path c 1 0 = x := by simp [path,foot,site,reach,x]
  have h₂ : path c (-1) 0 = y := by simp [path,foot,site,reach,y]
  rw [h₁] at hx
  rw [h₂] at hy
  exact nonneg_of_mul_nonneg_right (by linarith only [hx,hy,he] :
    0 ≤ Real.pi * ∑ k ∈ s, p k * drift (2*c) k) Real.pi_pos
end Turn

theorem drift_good {x : ℝ} (hx : 0 ≤ x) : Admissible (drift x) := by
  rcases hx.eq_or_lt with rfl|hp
  · have h : drift 0 = atom 1 := by
      funext k
      simp [drift,laguerre,atom,zero_pow_eq,bin,ite_div]
    rw [h]
    exact atom_good _ zero_le_one
  obtain ⟨a,t⟩ := turn_exists (half_pos hp)
  simpa only [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)] using t.good
end Lag
