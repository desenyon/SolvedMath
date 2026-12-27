module
public import M.Exchange

@[expose] public section
noncomputable section
namespace Modulus
open Equiv Finset Real

def lo (m a : ℝ) := (6*a-4*m)/21
def line (m : ℝ) := 4*m/3-51/100
def hi (m a : ℝ) := ((6/7)*line m/4-2*(1/4-a))/6

theorem low_budget {m a n p t : ℝ} (ha : a = 2*p-m) (hp : 0 ≤ p) (hp' : p ≤ n)
    (hn : 0 < n) (hb : 3*a ≤ n) (ht : a ≤ t) :
    lo m a ≤ value (1-n) p t p := by
  have he : a-p/3 ≤ (n-p)/n*a := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hn]
    nlinarith [mul_le_mul_of_nonneg_left hb hp]
  have hv := he.trans (mul_le_mul_of_nonneg_left ht (div_nonneg (sub_nonneg.mpr hp') hn.le))
  unfold value lo
  rw [sub_sub_cancel,mul_div_assoc]
  linarith

theorem ratio_line {m p : ℝ} (_hm : 2/5 ≤ m) (hu : m ≤ 1) (hp : p ≤ 1/2)
    (ha : 2*p-m ≤ 1/4) : line m ≤ (m-p)/(1-p) := by
  rw [le_div_iff₀ (by linarith : 0 < 1-p)]
  have h : line m ≤ 1 := by unfold line; linarith
  have hv := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr h)
  unfold line at *
  nlinarith [sq_nonneg (m-553/800)]

theorem high_budget {m a p d t f : ℝ} (ha : a = 2*p-m) (hm : 2/5 ≤ m) (hu : m ≤ 1)
    (hp : p ≤ 1/2) (ht : 0 ≤ t) (hd : t ≤ d) (ht' : t ≤ 1/4)
    (hb : a ≤ t) (hq : a + f - d ≤ t) :
    hi m a ≤ value p (1-m) d f := by
  have hl : 0 ≤ line m := by unfold line; linarith
  have hu' : (6/7)*line m ≤ 2 := by unfold line; linarith
  have hr := ratio_line hm hu hp (by linarith)
  have he := mul_le_mul hr hd ht (hl.trans hr)
  have hw := mul_le_mul_of_nonneg_right hu' (sub_nonneg.mpr ht')
  unfold hi value
  rw [show 1-p-(1-m) = m-p by ring,mul_div_assoc (6/7) (m-p)]
  linarith

variable {I : Type} [Fintype I] [LinearOrder I]
namespace Law.Regular
variable {L : Law I} (R : L.Regular)
include R

theorem low {i j : I} (h : i ≠ j) :
    lo (L.moved i) (L.excess i j) ≤ L.bonus j i j i := by
  apply le_trans _ (L.bonus_bound h h.symm (by have := (R.interior j).1; unfold moved at this; linarith))
  rw [R.sym j i,show L.p j j = 1-L.moved j by unfold moved;ring]
  exact low_budget rfl (L.p_nn i j) ((R.sym i j).trans_le (L.p_le h.symm))
    (R.interior j).1 (R.neighbor h) (R.small h)

theorem high {i j : I} (h : i ≠ j) (hm : 2/5 ≤ L.moved i) :
    hi (L.moved i) (L.excess i j) ≤ L.bonus i j j i := by
  apply le_trans _ (L.bonus_bound h.symm h.symm (by linarith [R.half h]))
  rw [show L.p i i = 1-L.moved i by unfold moved;ring,L.pair_sym j i j i]
  exact high_budget rfl hm (R.interior i).2.le (R.half h) (L.swap_nn i j) (R.compare h)
    (R.quarter h) (R.small h) (R.joint h)

theorem conflict {i j k : I} (h : i ≠ j) (h' : j ≠ k)
    (hm : L.moved i ≤ 2/5) (ha : 3/20 ≤ L.excess i j) : L.excess j k < 3/20 := by
  by_cases e : i = k
  · subst k
    have hnb := R.neighbor h
    unfold excess at *
    linarith [R.sym i j]
  linarith [R.other h' h.symm (Ne.symm e),R.small h,L.swap_sym i j,R.quarter h']

end Law.Regular
end Modulus
