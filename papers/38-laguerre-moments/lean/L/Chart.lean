module
public import L.HalfArc
public import L.Residue
@[expose] public section
noncomputable section
namespace Lag
open Complex Set

theorem chart_real (t : ℝ) : chart t = ↑(Real.exp (2*t) - 1) := by
  unfold chart
  push_cast
  rfl

theorem chart_jump {f : ℂ → ℂ} {c : ℝ} (h : Jump f c)
    (hc : ArcRegular (fun z => f (chart z) / chart z * (2 * exp (2*z)))) :
    traceArc (fun z => f (chart z) / chart z * (2 * exp (2*z))) = c := by
  obtain ⟨G,hG,hc'⟩ := h
  rw [trace_primitive (G:=G ∘ chart) hc (fun x hx =>
    (hG _ (chart_upper hx)).comp _ (chart_deriv _))]
  change ((G (chart (-1))).im - (G (chart 1)).im)/Real.pi = c
  rw [show chart (-1) = ↑(Real.exp (2 * -1) - 1) by simpa only [ofReal_neg,ofReal_one] using chart_real (-1),
      show chart 1 = ↑(Real.exp (2 * 1) - 1) by simpa only [ofReal_one] using chart_real 1,
      hc' _ _ (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num)))
        (sub_neg.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))]
  field_simp [Real.pi_pos]

theorem pow_ne_deriv {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    HasDerivAt (fun w => w^n) (n*z^n/z) z := by
  cases n with
  | zero => simpa using hasDerivAt_const z (1:ℂ)
  | succ n =>
    convert (hasDerivAt_id' z).pow (n+1) using 1
    simp only [Nat.add_sub_cancel,mul_one,pow_succ]
    field_simp

theorem ratio_jump (i j : ℕ) :
    Jump (fun z => z^i / z^j) (if i=j then 1 else 0) := by
  split
  next h =>
    apply (jump_exp 0).congr
    intro z hz
    simp [h,div_self (pow_ne_zero _ hz.ne)]
  next h =>
    have hn : (i:ℂ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    refine ⟨fun z => (z^i / z^j) / (i-j : ℂ),?_,?_⟩
    · intro z hz
      have he := hz.ne
      convert ((pow_ne_deriv he i).div (pow_ne_deriv he j) (pow_ne_zero _ he)).div_const
        (i-j:ℂ) using 1
      field_simp
    · intro x y _ _
      have e (a : ℝ) : (((a:ℂ)^i / a^j) / (i-j:ℂ)).im = 0 := by
        rw [←ofReal_pow,←ofReal_pow,←ofReal_div,←ofReal_natCast,←ofReal_natCast,←ofReal_sub,
          ←ofReal_div,ofReal_im]
      rw [e,e,sub_zero,mul_zero]

def pole (i j : ℕ) (z : ℂ) := chart z ^ i / chart z ^ j / chart z * (2*exp (2*z))

theorem pole_ct (i j : ℕ) : ArcRegular (pole i j) := by
  have hc : Continuous (fun x => chart (ang x)) := by unfold chart;fun_prop
  have hn (x) (hx : x ∈ Icc 0 Real.pi) := (chart_upper hx).ne
  exact (((hc.continuousOn.pow _).div (hc.continuousOn.pow _)
    (fun x hx => pow_ne_zero _ (hn x hx))).div hc.continuousOn hn).mul
      (show Continuous (fun x => 2*exp (2*ang x)) by fun_prop).continuousOn

theorem trace_pole (i j : ℕ) :
    traceArc (pole i j) = if i=j then 1 else 0 :=
  chart_jump (ratio_jump i j) (pole_ct i j)

def binPole (m n : ℕ) (z : ℂ) := exp (2*z)^m / chart z^n / chart z * (2*exp (2*z))

theorem binPole_ct (m n : ℕ) : ArcRegular (binPole m n) := by
  have hc : Continuous (fun x => chart (ang x)) := by unfold chart;fun_prop
  have hn (x) (hx : x ∈ Icc 0 Real.pi) := (chart_upper hx).ne
  have he : Continuous (fun x => exp (2*ang x)) := by fun_prop
  exact (((he.continuousOn.pow _).div (hc.continuousOn.pow _)
    (fun x hx => pow_ne_zero _ (hn x hx))).div hc.continuousOn hn).mul
      (continuous_const.mul he).continuousOn

theorem trace_binPole (m n : ℕ) : traceArc (binPole m n) = bin m n := by
  have e : binPole m n = fun z =>
      ∑ i ∈ Finset.range (m+1), (bin m i : ℂ) * pole i n z := by
    funext z
    unfold binPole
    rw [show exp (2*z)^m = (chart z+1)^m by rw [chart,sub_add_cancel],add_pow,
      Finset.sum_div,Finset.sum_div,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pole,one_pow,bin,ofReal_natCast]
    ring
  rw [e,trace_sum _ (fun i z => (bin m i : ℂ) * pole i n z)
    (fun i _ => continuousOn_const.mul (pole_ct i n))]
  simp only [trace_mul,trace_pole,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_range]
  split
  · rfl
  next h => simp [bin,Nat.choose_eq_zero_of_lt (show m < n by omega)]
end Lag
