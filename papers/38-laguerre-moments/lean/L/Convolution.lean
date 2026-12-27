module
public import L.Bessel
public import L.Integral
public import Mathlib.Data.Nat.Choose.Vandermonde

@[expose] public section
noncomputable section
namespace Lag
open Finset Real MeasureTheory Set

theorem along_row (j n : ℕ) :
    bin (j+n) n = ∑ i ∈ range (n+1), bin j i * bin n i := by
  unfold bin
  rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  exact sum_congr rfl fun i hi => by rw [Nat.choose_symm (mem_range_succ_iff.mp hi)]

theorem lag_sum (j : ℕ) (z : ℝ) :
    HasSum (fun n => bin (j+n) n * (z^n/fac n)) (exp z * laguerre j (-z)) := by
  let f := fun i => bin j i * z^i / fac i
  have e (i) (hi : i ∉ range (j+1)) : f i = 0 := by
    simp only [Finset.mem_range] at hi
    simp [f,bin,Nat.choose_eq_zero_of_lt (show j < i by omega)]
  have hf : Summable f := summable_of_ne_finset_zero e
  have h := hasSum_sum_range_mul_of_summable_norm hf.norm (exp_sum z).summable.norm
  rw [tsum_eq_sum e,(exp_sum z).tsum_eq,mul_comm] at h
  rw [laguerre,neg_neg]
  refine h.congr_fun fun n => ?_
  rw [along_row,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have le := mem_range_succ_iff.mp hi
  have ha := fp i
  have hb := fp (n-i)
  have hc := fp n
  unfold f
  field_simp
  rw [←bin_fac le,show z^n = z^i * z^(n-i) by rw [←pow_add,Nat.add_sub_of_le le]]
  ring

def kernel (j : ℕ) (z : ℝ) (n : ℕ) (x : ℝ) := exp (-x)*x^j/fac j * bt (z*x) n

theorem kernel_integral (j n : ℕ) (z : ℝ) :
    IntegrableOn (kernel j z n) (Ioi 0) ∧
    (∫ x in Ioi 0, kernel j z n x) = bin (j+n) n * (z^n/fac n) := by
  let c := z^n/(fac j*fac n^2)
  have e : kernel j z n = fun x => c * (exp (-x)*x^(j+n)) := by
    funext x
    unfold kernel bt c
    rw [pow_add,mul_pow]
    ring
  rw [e]
  refine ⟨(exp_int _).integrable.const_mul _,?_⟩
  rw [integral_const_mul,exp_fac,←bin_fac (show n ≤ j+n by omega),Nat.add_sub_cancel]
  have ha := fp n
  have hb := fp j
  unfold c
  field_simp

theorem kernel_series (j : ℕ) (z : ℝ) :
    (∫ x in Ioi 0, exp (-x)*x^j/fac j * bes (z*x)) = exp z * laguerre j (-z) := by
  have hs : Summable (fun n => ∫ x in Ioi 0, ‖kernel j z n x‖) := by
    apply (lag_sum j |z|).summable.congr
    intro n
    rw [←(kernel_integral j n |z|).2]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx' : 0 < x := hx
    simp [kernel,bt,abs_of_pos hx',abs_of_pos (fp _)]
  rw [←(lag_sum j z).tsum_eq]
  simp_rw [←(kernel_integral j _ z).2]
  rw [integral_tsum_of_summable_integral_norm (fun n => (kernel_integral j n z).1.integrable) hs]
  simp only [kernel,bes,tsum_mul_left]
end Lag
