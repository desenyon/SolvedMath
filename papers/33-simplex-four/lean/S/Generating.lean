module
public import S.Kernel
@[expose] public section
noncomputable section
namespace Four
open Real Set
open scoped ComplexConjugate

theorem ct_ker {u : ℝ} (hu : small u) :
    Continuous (fun p : ℝ × ℝ => ker (high p.1) (high p.2) u) := by
  unfold ker
  apply Continuous.inv₀
  · unfold disc lin; fun_prop
  · exact fun t => (sqrt_pos.mpr (disc_pos hu (high_mem t.1) (high_mem t.2))).ne'

theorem geometric_core (x y t : ℝ) {u : ℝ} (hu : small u) :
    ‖(u:ℂ)*core x y t‖ ≤ 1/2 := by
  rw [norm_mul,Complex.norm_of_nonneg hu.1]
  linarith [mul_le_mul_of_nonneg_left (core_bound x y t) hu.1,hu.2]

def generating (u : ℝ) := mean fun y => mean fun x => ker (high x) (high y) u

theorem ct_slice {X : Type} [TopologicalSpace X] {f : X → ℝ → ℂ}
    (h : Continuous (Function.uncurry f)) (x : X) : Continuous (f x) :=
  h.comp (continuous_const.prodMk continuous_id)

theorem gf_series {u : ℝ} (hu : small u) :
    HasSum (fun k => (u:ℂ)^k*(vals k:ℂ)) (generating u:ℂ) := by
  let f := fun (k : ℕ) x y t => ((u:ℂ)*core x y t)^k
  have hf (k : ℕ) : Continuous (fun a : (ℝ × ℝ) × ℝ => f k a.1.1 a.1.2 a.2) :=
    (continuous_const.mul core_ct).pow _
  have h1 (k x y t) : ‖f k x y t‖ ≤ (1/2:ℝ)^k :=
    (norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (geometric_core x y t hu) _)
  have hg := summable_geometric_of_lt_one (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num)
  have h2 (x y) : HasSum (fun k => ave (f k x y)) (ker (high x) (high y) u:ℂ) := by
    rw [←ave_ker x y hu]
    apply ave_series (f:=fun k => f k x y) (g:=fun t => (1-(u:ℂ)*core x y t)⁻¹) (fun k => ct_slice (f:=fun (a : ℝ × ℝ) => f k a.1 a.2) (hf k) (x,y))
      hg (fun k t => h1 k x y t)
    exact fun t => hasSum_geometric_of_norm_lt_one ((geometric_core x y t hu).trans_lt (by norm_num))
  have hc (k) : Continuous (fun a : ℝ × ℝ => ave (f k a.1 a.2)) :=
    ave_ct (fun (a : ℝ × ℝ) => f k a.1 a.2) (hf k)
  have h3 (x) : HasSum (fun k => ave (fun y => ave (f k x y)))
      (ave fun y => (ker (high x) (high y) u:ℂ)) :=
    ave_series (f:=fun k y => ave (f k x y)) (g:=fun y => (ker (high x) (high y) u:ℂ))
      (fun k => ct_slice (f:=fun x y => ave (f k x y)) (hc k) x)
      hg (fun k y => ave_bound (h1 k x y)) (h2 x)
  have hh : HasSum (fun k => ave (fun x => ave (fun y => ave (f k x y))))
      (ave fun x => ave fun y => (ker (high x) (high y) u:ℂ)) :=
    ave_series (f:=fun k x => ave (fun y => ave (f k x y)))
      (g:=fun x => ave fun y => (ker (high x) (high y) u:ℂ))
      (fun k => ave_ct (fun x y => ave (f k x y)) (hc k))
      hg (fun k x => ave_bound fun y => ave_bound (h1 k x y)) h3
  rw [ave_swap (fun x y => (ker (high x) (high y) u:ℂ)) (Complex.continuous_ofReal.comp (ct_ker hu))] at hh
  simp only [f,mul_pow,ave_mul,←vals_triple,mean_cast] at hh
  exact hh
end Four
