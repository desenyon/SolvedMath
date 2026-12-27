module
public import L.Phase
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section
noncomputable section
namespace Lag
open Real
open Set hiding pi

def gap (a b : ℝ) := cosh a - cos b
def absc (a b : ℝ) := (sinh a - a*sinc b) / gap a b
def cap (a b : ℝ) := 2*(a^2+b^2)*sinc b / gap a b

@[simp] theorem gap_neg (a b : ℝ) : gap (-a) b = gap a b := by simp [gap]
@[simp] theorem absc_neg (a b : ℝ) : absc (-a) b = -absc a b := by simp [absc];ring
@[simp] theorem cap_neg (a b : ℝ) : cap (-a) b = cap a b := by simp [cap]
@[simp] theorem absc_zero (b : ℝ) : absc 0 b = 0 := by simp [absc]

theorem strip_gap_pos (a : ℝ) {b : ℝ} (h : b ∈ Ioc 0 π) : 0 < gap a b := by
  have hc := cos_lt_cos_of_nonneg_of_le_pi le_rfl h.2 h.1
  rw [cos_zero] at hc
  exact sub_pos.mpr (hc.trans_le (one_le_cosh _))

theorem sinc_lt {b : ℝ} (h : 0 < b) : sinc b < 1 := by
  rw [sinc_of_ne_zero h.ne',div_lt_one h]
  exact sin_lt h

theorem cos_lt_sinc {b : ℝ} (h : b ∈ Ioc 0 π) : cos b < sinc b := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope sin cos h.1 continuous_sin.continuousOn
    (fun x _ => hasDerivAt_sin x)
  rw [sin_zero,sub_zero,sub_zero] at he
  rw [sinc_of_ne_zero h.1.ne',←he]
  exact cos_lt_cos_of_nonneg_of_le_pi hc.1.le h.2 hc.2

theorem hyper_pos {a : ℝ} (ha : 0 < a) : 0 < a*cosh a - sinh a := by
  let f := fun x => x*cosh x - sinh x
  have hd (x : ℝ) : HasDerivAt f (x*sinh x) x := by
    convert (((hasDerivAt_id' x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)) using 1
    ring
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f (fun x => x*sinh x) ha
    (show Continuous f by unfold f;fun_prop).continuousOn (fun x _ => hd x)
  simp only [f,sinh_zero,zero_mul,sub_zero] at he
  rw [eq_div_iff ha.ne'] at he
  rw [←he]
  exact mul_pos (mul_pos hc.1 (sinh_pos_iff.mpr hc.1)) ha

theorem hyper_strict {a : ℝ} (ha : 0 < a) : 2*(cosh a-1) < a*sinh a := by
  let f := fun x => x*sinh x - 2*(cosh x-1)
  have hd (x : ℝ) : HasDerivAt f (x*cosh x - sinh x) x := by
    convert (((hasDerivAt_id' x).mul (hasDerivAt_sinh x)).sub
      (((hasDerivAt_cosh x).sub_const 1).const_mul 2)) using 1
    ring
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f _ ha
    (show Continuous f by unfold f;fun_prop).continuousOn (fun x _ => hd x)
  simp only [f,cosh_zero,sub_self,zero_mul,mul_zero,sub_zero] at he
  rw [eq_div_iff ha.ne'] at he
  exact sub_pos.mp (he ▸ mul_pos (hyper_pos hc.1) ha)

theorem hyper_bound (a : ℝ) : 2*(cosh a-1) ≤ a*sinh a := by
  rcases lt_trichotomy a 0 with h|h|h
  · simpa using (hyper_strict (neg_pos.mpr h)).le
  · simp [h]
  exact (hyper_strict h).le
end Lag
