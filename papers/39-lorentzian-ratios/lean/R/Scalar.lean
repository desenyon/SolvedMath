module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Ratios

def gain (r : ℝ) := (1 - r) / 4

lemma pow_sep {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 < δ) :
    x ^ (1 + δ) = x * x ^ δ := by
  rcases hx.eq_or_lt with h|h
  · rw [← h, Real.zero_rpow (by linarith : (1:ℝ)+δ ≠ 0), zero_mul]
  · rw [Real.rpow_add h, Real.rpow_one]

lemma pow_aux {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 < δ) (hl : δ ≤ 1) :
    x ^ (1 + δ) ≤ x * (δ*x + (1-δ)) := by
  rw [pow_sep hx hδ]
  apply mul_le_mul_of_nonneg_left _ hx
  have h := Real.geom_mean_le_arith_mean2_weighted hδ.le (sub_nonneg.mpr hl) hx
    (show (0:ℝ) ≤ 1 by norm_num) (show δ + (1-δ) = 1 by ring)
  simpa using h

lemma split_unit {a b c r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b = 2) (hr : 0 ≤ r) (hl : r < 1)
    (hc : c^2 ≤ a^(1+gain r) * b^(1+gain r)) :
    (1+r) * (a^(1+gain r) + b^(1+gain r)) + (1-r) * (2*c) ≤ 4 := by
  have hp : 0 < gain r := by unfold gain; linarith
  have ht : gain r ≤ 1 := by unfold gain; linarith
  have hs : a^(1+gain r) + b^(1+gain r) ≤ 2 + 2 * gain r * (1-a*b) := by
    have e : b = 2 - a := by linarith
    refine (add_le_add (pow_aux ha hp ht) (pow_aux hb hp ht)).trans ?_
    rw [e]; exact le_of_eq (by ring)
  have hm : a*b ≤ 1 := by nlinarith [sq_nonneg (a-b), congrArg (· ^ 2) hab]
  have hq : 2*c ≤ 1+a*b := by
    rw [← Real.mul_rpow ha hb, pow_sep (mul_nonneg ha hb) hp] at hc
    have hv : (a*b)^gain r ≤ 1 :=
      (Real.rpow_le_rpow (mul_nonneg ha hb) hm hp.le).trans (by simp)
    nlinarith [mul_le_mul_of_nonneg_left hv (mul_nonneg ha hb), sq_nonneg (c-1)]
  apply (add_le_add (mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ 1+r))
    (mul_le_mul_of_nonneg_left hq (by linarith : 0 ≤ 1-r))).trans
  unfold gain
  nlinarith only [mul_nonneg (sq_nonneg (1-r)) (sub_nonneg.mpr hm)]

lemma split_bound {a b c r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hl : r < 1)
    (hc : c^2 ≤ a^(1+gain r) * b^(1+gain r)) :
    (1+r) * (a^(1+gain r) + b^(1+gain r)) + (1-r) * (2*c) ≤
      4 * ((a+b)/2)^(1+gain r) := by
  let u := (a+b)/2
  have hp : 0 < gain r := by unfold gain; linarith
  by_cases h : u = 0
  · have ha' : a = 0 := by unfold u at h; linarith
    have hb' : b = 0 := by unfold u at h; linarith
    rw [ha',pow_sep (by simp) hp,zero_mul, zero_mul] at hc
    have hc' : c = 0 := by nlinarith
    simp [ha',hb',hc', Real.zero_rpow (by linarith : (1:ℝ)+gain r ≠ 0)]
  have hu : 0 < u := lt_of_le_of_ne (by unfold u; positivity) (Ne.symm h)
  let v := u^(1+gain r)
  have hv : 0 < v := Real.rpow_pos_of_pos hu _
  have hadd : a/u + b/u = 2 := by
    rw [← add_div, div_eq_iff hu.ne']
    unfold u; ring
  have hc' : (c/v)^2 ≤ (a/u)^(1+gain r) * (b/u)^(1+gain r) := by
    rw [div_pow, Real.div_rpow ha hu.le, Real.div_rpow hb hu.le, div_mul_div_comm,
      ← sq]
    exact div_le_div_of_nonneg_right hc (sq_nonneg v)
  have H := split_unit (by positivity) (by positivity) hadd hr hl hc'
  rw [Real.div_rpow ha hu.le, Real.div_rpow hb hu.le] at H
  change (1+r)*(a^(1+gain r)/v + b^(1+gain r)/v)+(1-r)*(2*(c/v)) ≤ 4 at H
  rw [← add_div, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div,
    div_le_iff₀ hv] at H
  exact H
