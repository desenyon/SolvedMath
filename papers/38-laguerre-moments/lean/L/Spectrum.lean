module
public import L.Chart
public import L.Square

@[expose] public section
noncomputable section
namespace Lag
open Complex Finset
open scoped ComplexConjugate

theorem chart_sinh (z : ℂ) : chart z = 2*exp z*sinh z := by
  unfold chart sinh
  rw [two_mul,exp_add,exp_neg]
  have := exp_ne_zero z
  field_simp

theorem arc_sinh {x : ℝ} (hx : x ∈ Set.Icc 0 Real.pi) : sinh (ang x) ≠ 0 :=
  right_ne_zero_of_mul ((chart_sinh _).symm ▸ (chart_upper hx).ne : 2 * exp (ang x) * sinh (ang x) ≠ 0)

def ray (z : ℂ) (x : ℝ) := (cosh z - Real.cos x)/sinh z

theorem factor_ray (z : ℂ) (x : ℝ) :
    ray z x = (exp z * ang x + -1)*(exp z * conj (ang x) + -1)/chart z := by
  have e : ang x + conj (ang x) = 2*(Real.cos x:ℂ) := by
    rw [ang,exp_mul_I,←ofReal_sin,←ofReal_cos]
    simp only [map_add,map_mul,conj_ofReal,conj_I]
    ring
  have h : (exp z * ang x + -1)*(exp z * conj (ang x) + -1) =
      2*exp z * (cosh z - Real.cos x) := by
    rw [cosh,exp_neg]
    have h0 := exp_ne_zero z
    field_simp
    linear_combination exp z ^ 2 * (ang_mul x) - exp z * e
  rw [h,chart_sinh,ray,mul_div_mul_left _ _ (mul_ne_zero two_ne_zero (exp_ne_zero z))]

theorem ave_power (z : ℂ) (n : ℕ) :
    ave (fun x => (exp z * ang x + -1)^n * (exp z * conj (ang x) + -1)^n) =
      ∑ i ∈ range (n+1), (↑(bin n i ^ 2):ℂ) * exp (2*z)^i := by
  let s := range (n+1)
  let c := fun i => exp z ^ i * (-1)^(n-i) * (bin n i:ℂ)
  let f := fun i j x => c i * c j * (ang x^i * conj (ang x)^j)
  have e (x) : (exp z * ang x + -1)^n * (exp z * conj (ang x) + -1)^n =
      ∑ i ∈ s, ∑ j ∈ s, f i j x := by
    rw [add_pow,add_pow,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold f c bin
    rw [mul_pow,mul_pow]
    push_cast
    ring
  have hc (i j) : Continuous (f i j) := by unfold f;fun_prop
  simp_rw [e]
  rw [ave_sum s (fun i x => ∑ j ∈ s, f i j x)
    (fun _ _ => continuous_finsetSum _ fun _ _ => hc _ _)]
  refine sum_congr rfl fun i hi => ?_
  rw [ave_sum s (f i) (fun _ _ => hc _ _)]
  simp only [f,ave_mul,ave_orth,mul_ite,mul_one,mul_zero,sum_ite_eq]
  rw [ite_eq_left (show i ∈ s from hi),←sq]
  simp only [c,mul_pow,←pow_mul,show (n-i)*2=2*(n-i) by omega,pow_mul (-1:ℂ) 2,
    neg_sq,one_pow,mul_one,two_mul z,exp_add,ofReal_pow]
  ring

end Lag
