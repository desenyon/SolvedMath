module
public import M.Wick
public import M.Affine

@[expose] public section
noncomputable section
namespace Transposition
open Real Finset MeasureTheory Modulus
open scoped ComplexConjugate
variable {D I : Type} [Fintype D] [Fintype I] [DecidableEq I]

def slope (v u : D → ℂ) := ∑ d, conj (v d) * u d
def intercept (v z u : D → ℂ) := observe u z - slope v u * observe v z

theorem affine_observe (v z u : D → ℂ) (t : ℂ) :
    observe u (shuttle v (z,t)).1 = slope v u * t + intercept v z u := by
  have h : observe u (shuttle v (z,t)).1 = observe u z +
      (∑ d, u d * conj (v d)) * (t-observe v z) := by
    simp only [observe,shuttle,mul_add,←mul_assoc,sum_add_distrib,←sum_mul]
  rw [h,intercept,slope]
  simp_rw [mul_comm (u _) (conj _)]
  ring

def productSq (V : I → D → ℂ) (z : D → ℂ) := ∏ i, ‖observe (V i) z‖^2
def dropRow (V : I → D → ℂ) (i : I) (j : {j : I // j ≠ i}) := V j
def topPart (v : D → ℂ) (V : I → D → ℂ) (z : D → ℂ) :=
  ∑ i, ‖slope v (V i)‖^2 * productSq (dropRow V i) z
def basePart (v : D → ℂ) (V : I → D → ℂ) (z : D → ℂ) :=
  ‖observe v z‖^2 * productSq V z

omit [DecidableEq I] in
theorem moments_sq (V : I → D → ℂ) : Moments (productSq V) :=
  Moments.prod univ (fun i z => ‖observe (V i) z‖^2)
    (fun i _ => (Moments.observe (V i)).square)

theorem top_int (v : D → ℂ) (V : I → D → ℂ) : Integrable (topPart v V) (cloud D) :=
  integrable_finsetSum univ (fun i _ => (moments_sq (dropRow V i)).int.const_mul _)

omit [DecidableEq I] in
theorem base_int (v : D → ℂ) (V : I → D → ℂ) : Integrable (basePart v V) (cloud D) :=
  ((Moments.observe v).square.mul (moments_sq V)).int

theorem cloud_bound (v : D → ℂ) (V : I → D → ℂ) (hv : normalized v)
    {k n : ℕ} (h : Fintype.card I ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hs : 10 * exp (22*k) ≤ rate n k) :
    (∫ z, topPart v V z ∂cloud D) ≤ rate n k * ∫ z, basePart v V z ∂cloud D := by
  have ht := shuttle_int hv (top_int v V)
  have hb := shuttle_int hv (base_int v V)
  rw [←shuttle_integral hv,←shuttle_integral hv (basePart v V),
    integral_prod _ ht,integral_prod _ hb,←integral_const_mul]
  apply integral_mono ht.integral_prod_left (hb.integral_prod_left.const_mul _)
  intro z
  have a := affine_bound (fun i => slope v (V i)) (fun i => intercept v z (V i)) h hk hkn hs
  simp only [topPart,basePart,productSq,dropRow,observe_shuttle hv,affine_observe]
  exact a

theorem scaled_cloud (v : D → ℂ) (V : I → D → ℂ) (hv : 0 < (slope v v).re)
    {k n : ℕ} (h : Fintype.card I ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hs : 10 * exp (22*k) ≤ rate n k) :
    (∫ z, topPart v V z ∂cloud D) ≤ rate n k * ∫ z, basePart v V z ∂cloud D := by
  let r := √(slope v v).re
  have hr : 0 < r := sqrt_pos.mpr hv
  let u := fun d => v d / r
  have e : slope v v = (r:ℂ)^2 := by
    rw [←Complex.ofReal_pow,show r^2 = _ from sq_sqrt hv.le]
    simp only [slope,Complex.re_sum,Complex.ofReal_sum]
    exact sum_congr rfl fun d _ => by rw [mul_comm,Complex.mul_conj]; simp
  have hu : normalized u := by
    have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    simp only [normalized,u,map_div₀,Complex.conj_ofReal,div_mul_div_comm,←sum_div,←sq]
    change slope v v / (r:ℂ)^2 = 1
    rw [e,div_self (by positivity)]
  have m (w : D → ℂ) : slope u w = slope v w / r := by
    simp only [slope,u,map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,←sum_div]
  have b (z : D → ℂ) : observe u z = observe v z / r := by
    simp only [observe,u,div_mul_eq_mul_div,←sum_div]
  have ht (z : D → ℂ) : topPart u V z = topPart v V z / r^2 := by
    simp only [topPart,m,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
      div_pow,div_mul_eq_mul_div,sum_div]
  have hb (z : D → ℂ) : basePart u V z = basePart v V z / r^2 := by
    rw [basePart,b,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
      div_pow,div_mul_eq_mul_div]; rfl
  have a := cloud_bound u V hu h hk hkn hs
  simp_rw [ht,hb] at a
  rw [integral_div,integral_div,←mul_div_assoc] at a
  exact (div_le_div_iff_of_pos_right (by positivity : 0 < r^2)).mp a

end Transposition
