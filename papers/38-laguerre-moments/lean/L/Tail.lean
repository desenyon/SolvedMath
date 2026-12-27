module
public import L.Null
public import L.SpectralTrace
@[expose] public section
noncomputable section
namespace Lag
open Complex Set Filter Metric Topology Finset

def partialExp (n : ℕ) (q : ℝ) (z : ℂ) := ∑ i ∈ range (n+1), (q*z)^i / i.factorial
def rest (n : ℕ) (q : ℝ) (z : ℂ) := (exp (q*z) - partialExp n q z)/z^(n+1)
def restExt (n : ℕ) (q : ℝ) :=
  Function.update (rest n q) (0:ℂ) ((𝓝[≠] 0).limUnder (rest n q))

theorem disc_mem : disc ∈ 𝓝 (0:ℂ) := ball_mem_nhds _ (by norm_num : (0:ℝ) < 3/2)

theorem rest_diff (n : ℕ) (q : ℝ) : DifferentiableOn ℂ (restExt n q) disc := by
  apply differentiableOn_update_limUnder_of_bddAbove disc_mem
  · intro z hz
    have h : z ≠ 0 := hz.2
    apply DifferentiableAt.differentiableWithinAt
    unfold rest partialExp
    fun_prop (disch:=exact pow_ne_zero _ h)
  refine ⟨|q|^(n+1) * Real.exp (|q| *(3/2)),?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have h : z ≠ 0 := hz.2
  have hn := norm_pos_iff.mpr h
  rw [Function.comp_apply,rest,Complex.norm_div,Complex.norm_pow,div_le_iff₀ (by positivity)]
  refine (norm_exp_sub_sum_le_norm_mul_exp (q*z) (n+1)).trans ?_
  rw [Complex.norm_mul,norm_real,Real.norm_eq_abs,mul_pow,mul_right_comm]
  have hm := (mem_disc.mp hz.1).le
  gcongr

theorem rest_eq (n : ℕ) (q : ℝ) {z : ℂ} (hz : z ≠ 0) :
    restExt n q z = (exp (q*z) - partialExp n q z)/z^(n+1) := by
  rw [restExt,Function.update_of_ne hz,rest]

theorem slope_two_diff : Differentiable ℂ (slopeExp 2) := by
  rw [slopeExp,←differentiableOn_univ,differentiableOn_dslope (by simp)]
  fun_prop

theorem slope_two_ne {z : ℂ} (hz : z ∈ disc) : slopeExp 2 z ≠ 0 := by
  by_cases h : z = 0
  · rw [h,slopeExp,dslope_same,
      (((hasDerivAt_id' (0:ℂ)).const_mul (↑(2:ℝ):ℂ)).cexp).deriv]
    simp
  rw [slopeExp_eq _ h,ofReal_ofNat]
  exact div_ne_zero (disc_chart hz h) h

def regularSpec (n : ℕ) (z : ℂ) :=
  (∑ i ∈ range (n+1), (↑(bin n i ^ 2):ℂ) * exp (2*z)^i) /
    slopeExp 2 z ^ (n+1) * (2*exp z)

theorem regularSpec_diff (n : ℕ) : DifferentiableOn ℂ (regularSpec n) disc := by
  intro z hz
  have h := slope_two_ne hz
  have hd := slope_two_diff.differentiableAt (x:=z)
  apply DifferentiableAt.differentiableWithinAt
  unfold regularSpec
  fun_prop (disch:=exact pow_ne_zero _ h)

theorem regularSpec_eq (n : ℕ) {z : ℂ} (hz : z ∈ disc) (h : z ≠ 0) :
    regularSpec n z = z^(n+1) * spectral n z := by
  have hs : sinh z ≠ 0 := right_ne_zero_of_mul (by rw [←chart_sinh]; exact disc_chart hz h :
      2*exp z * sinh z ≠ 0)
  have he := exp_ne_zero z
  rw [spectral_exp,regularSpec,slopeExp_eq _ h,ofReal_ofNat,←chart,chart_sinh,div_pow,pow_succ]
  field_simp

end Lag
