module
public import L.Packet
public import L.Square

@[expose] public section
noncomputable section
namespace Lag
open Finset Real Set MeasureTheory

def mixedTerm (q x y : ℝ) (n : ℕ) :=
  ∑ i ∈ range (n+1), bt (q*y) i * (x^(n-i)/fac (n-i))

theorem mixed_series (q x y t : ℝ) :
    HasSum (fun n => mixedTerm q x y n * t^n) (exp (x*t) * bes (q*y*t)) := by
  have h := hasSum_sum_range_mul_of_summable_norm
    (bt_summable (q*y*t)).norm (exp_sum (x*t)).summable.norm
  rw [(exp_sum (x*t)).tsum_eq,mul_comm _ (exp (x*t))] at h
  refine h.congr_fun fun n => ?_
  rw [mixedTerm,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hle := mem_range_succ_iff.mp hi
  rw [show t^n = t^i*t^(n-i) by rw [←pow_add,Nat.add_sub_of_le hle]]
  simp only [bt,mul_pow]
  ring

theorem mixed_bound (q t : ℝ) (p : Packet) (n : ℕ) :
    ‖mixedTerm q p.1.val p.2.val n * t^n‖ ≤ mixedTerm |q| 2 4 n * |t|^n := by
  have hx : |p.1.val| ≤ 2 := abs_le.mpr p.1.property
  have hy : |p.2.val| ≤ 4 := by rw [abs_of_nonneg p.2.property.1];exact p.2.property.2
  rw [norm_mul,Real.norm_eq_abs (t^n),abs_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  unfold mixedTerm
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  simp only [Real.norm_eq_abs,bt,abs_mul,abs_div,abs_pow,abs_of_pos (fp _)]
  have h := fp i
  have g := fp (n-i)
  gcongr

variable {μ : Measure Packet} [IsFiniteMeasure μ]

theorem mixed_int (q : ℝ) (n : ℕ) :
    Integrable (fun p : Packet => mixedTerm q p.1.val p.2.val n) μ :=
  (show Continuous (fun p : Packet => mixedTerm q p.1.val p.2.val n) by
    unfold mixedTerm bt;fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem mixed_swap (μ : Measure Packet) [IsFiniteMeasure μ] (q t : ℝ) :
    (∫ p, exp (p.1.val*t) * bes (q*p.2.val*t) ∂μ) =
      ∑' n, (∫ p, mixedTerm q p.1.val p.2.val n ∂μ) * t^n := by
  let f := fun (n : ℕ) (p : Packet) => mixedTerm q p.1.val p.2.val n * t^n
  have hf (n) : Integrable (f n) μ := (mixed_int _ _).mul_const _
  have hs : Summable (fun n => ∫ p, ‖f n p‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg (fun p => norm_nonneg _)) ?_
      ((mixed_series |q| 2 4 |t|).summable.mul_left (μ.real univ))
    intro n
    simpa using integral_mono (hf n).norm (integrable_const _ (μ:=μ)) (fun p => mixed_bound q t p n)
  simp_rw [←integral_mul_const]
  rw [integral_tsum_of_summable_integral_norm hf hs]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p => (mixed_series _ _ _ _).tsum_eq.symm)

def CoeffLaw (μ : Measure Packet) :=
  ∀ (d : ℝ), d^2=1 → ∀ k n : ℕ,
    (∫ p, mixedTerm (freq d k) p.1.val p.2.val n ∂μ) =
     central k n * ((2*d)^n / fac n)

theorem CoeffLaw.joint (h : CoeffLaw μ) : Joint μ := by
  intro d hd k t _
  rw [mixed_swap,←(square_series k d t).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [h d hd,mul_pow]
  ring
end Lag
