module
public import S.Mix

@[expose] public section
noncomputable section
namespace Four
open Real Set MeasureTheory

theorem mean_add_const (g : ℝ → ℝ) (b : ℝ) (hg : Continuous g) :
    (mean fun x => g x+b) = mean g + b := by
  conv_rhs => rhs; rw [←mean_const b]
  unfold mean
  rw [intervalIntegral.integral_add (hg.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),add_div]

def interp (v : UnitSeg) (x : ℝ) := low x*v+high x

theorem interp_ge (v : UnitSeg) (x : ℝ) : (v:ℝ) ≤ interp v x := by
  unfold interp
  nlinarith [(high_mem x).1,v.property.2,split_add x]

theorem interp_mem (v : UnitSeg) (x : ℝ) : interp v x ∈ UnitSeg := by
  refine ⟨v.property.1.trans (interp_ge v x),?_⟩
  unfold interp
  nlinarith [(low_mem x).1,v.property.2,split_add x]

theorem interp_eq (v : UnitSeg) (x : ℝ) (u : U) :
    1-interp v x*u=low x*(1-(v:ℝ)*u)+high x*(1-(u:ℝ)) := by
  unfold interp
  linear_combination -split_add x

theorem bridge_avg (y v : UnitSeg) (u : U) :
    bridge y v u = mean fun x => integr y v (interp v x) u := by
  have hd := small_pos v.property u.property
  have ht : 0 < 1-(u:ℝ) := by linarith [u.property.2]
  have hc : Continuous fun x => (1-interp v x * u)⁻¹ :=
    Continuous.inv₀ (by unfold interp;fun_prop)
      (fun x => (small_pos (interp_mem v x) u.property).ne')
  unfold integr
  rw [mean_add_const, mean_mul]
  case hg => exact (continuous_const.mul hc)
  simp_rw [interp_eq]
  rw [bal_mean hd ht, mul_comm (1-(v:ℝ)*u) (1-(u:ℝ)),bridge]
  have he := mul_pos ht hd
  have hn := sqrt_pos.mpr he
  congr 1
  rw [mul_comm (v:ℝ) (u:ℝ)] at hn he ⊢
  field_simp
  rw [sq_sqrt he.le]
  ring

theorem bridge_mem (y v : UnitSeg) : (fun u : U => bridge y v u) ∈ hull H := by
  simp_rw [bridge_avg]
  refine mean_mem (hull_convex H) (hull_closed H) (fun x u => integr y v (interp v x) u) ?_
    (fun x => integr_mem y v ⟨_,interp_mem v x⟩ (interp_ge v x))
  have hc : Continuous fun p : ℝ × U => (1-interp v p.1 * p.2)⁻¹ :=
    Continuous.inv₀ (by unfold interp;fun_prop)
      (fun p => (small_pos (interp_mem v p.1) p.2.property).ne')
  unfold Function.uncurry integr
  exact Continuous.add (Continuous.mul (by fun_prop) hc) (by fun_prop)

def blend (y v : UnitSeg) (x : ℝ) (u : U) :=
  low x*(1-(v:ℝ)*u)+high x*bridge y v u

theorem blend_mem (y v : UnitSeg) (x : ℝ) : blend y v x ∈ hull H :=
  hull_convex H (d_mem v) (bridge_mem y v) (low_mem x).1 (high_mem x).1 (split_add x)

theorem harmonic_mem (y v : UnitSeg) : (fun u : U => harmonic y v u) ∈ hull K := by
  have he (u : U) : harmonic y v u = mean fun x => (blend y v x u)⁻¹ :=
    (bal_mean (small_pos v.property u.property)
      (bridge_pos y.property v.property u.property)).symm
  simp_rw [he]
  refine mean_mem (hull_convex K) (hull_closed K) (fun x u => (blend y v x u)⁻¹)
    ?_ (fun x => inverse_mem (blend_mem y v x))
  unfold Function.uncurry
  apply Continuous.inv₀
  · unfold blend bridge; fun_prop
  exact fun p => ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2)
    (h_lower (blend_mem y v p.1) p.2))

end Four
