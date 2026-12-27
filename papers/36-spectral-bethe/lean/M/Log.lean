module
public import M.Numeric
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
namespace Spectral
open Real Set
set_option maxHeartbeats 1800000

theorem mono_span {f d : ℝ → ℝ} {l r : ℝ} (lr : l ≤ r)
    (df : ∀ x ∈ Icc l r, HasDerivAt f (d x) x)
    (hd : ∀ x ∈ Icc l r, 0 ≤ d x) : f l ≤ f r := by
  have m : MonotoneOn f (Icc l r) :=
    monotoneOn_of_deriv_nonneg (convex_Icc l r)
      (fun x hx => (df x hx).continuousAt.continuousWithinAt)
      (fun x hx => (df x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => (df x (interior_subset hx)).deriv.symm ▸ hd x (interior_subset hx))
  exact m (left_mem_Icc.mpr lr) (right_mem_Icc.mpr lr) lr

def margin (a d x : ℝ) := log (1-x)+x+x^2*(a+d*x)
def rate (a d x : ℝ) := (1-x)*(2*a+3*d*x)-1

theorem margin_deriv (a d : ℝ) {x : ℝ} (hx : x < 1) :
    HasDerivAt (margin a d) (x/(1-x)*rate a d x) x := by
  have i := hasDerivAt_id' x
  have hl := ((hasDerivAt_const x (1:ℝ)).sub i).log (by dsimp; linarith)
  convert (hl.add i).add ((i.pow 2).mul ((hasDerivAt_const x a).add (i.const_mul d))) using 1
  · rfl
  unfold rate
  dsimp
  field_simp
  ring

theorem margin_nonneg {a d l r x : ℝ} (hl : 0 ≤ l) (hr : r < 1)
    (hd : 0 ≤ d) (ht : 3*d ≤ 2*a + 6*d*l)
    (ma : 0 ≤ margin a d l) (mb : 0 ≤ margin a d r)
    (xl : l ≤ x) (xr : x ≤ r) : 0 ≤ margin a d x := by
  have decr (t u : ℝ) (h : l ≤ t) (k : t ≤ u) : rate a d u ≤ rate a d t := by
    have h1 : 0 ≤ 2*a+3*d*(u+t)-3*d := by nlinarith
    unfold rate
    nlinarith [mul_nonneg (sub_nonneg.mpr k) h1]
  by_cases hs : 0 ≤ rate a d x
  · refine ma.trans (mono_span (d:=fun t => t/(1-t)*rate a d t) xl
      (fun t ht' => margin_deriv a d (lt_of_le_of_lt (ht'.2.trans xr) hr)) ?_)
    intro t ht'
    exact mul_nonneg (div_nonneg (hl.trans ht'.1)
      (sub_nonneg.mpr (ht'.2.trans (xr.trans hr.le)))) (hs.trans (decr t x ht'.1 ht'.2))
  · apply mb.trans
    apply neg_le_neg_iff.mp
    refine mono_span (f:=fun t => -margin a d t) (d:=fun t => -(t/(1-t)*rate a d t)) xr
      (fun t ht' => (margin_deriv a d (lt_of_le_of_lt ht'.2 hr)).neg) ?_
    intro t ht'
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg ((hl.trans xl).trans ht'.1) (sub_nonneg.mpr (ht'.2.trans hr.le)))
      ((decr x t xl ht'.1).trans (le_of_not_ge hs)))

def k1 (x : ℝ) := 773/1000+1112/1000*(x-1/2)
def k2 (x : ℝ) := 913/1000+215/100*(x-169/270)

theorem log_half : -(693148/1000000) ≤ log ((1:ℝ)/2) ∧
    log ((1:ℝ)/2) ≤ -(693147/1000000) := by
  have h := Cert.log_box (x:=1/2) (l:=-(693148/1000000)) (h:=-(693147/1000000))
    (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem log_mid : -(983302/1000000) ≤ log ((101:ℝ)/270) := by
  have h := (Cert.log_box (x:=101/270) (l:=-(983302/1000000)) (h:=-(983301/1000000))
    (by decide +kernel)).1
  norm_num at h ⊢
  exact h

theorem log_end : -(1696450/1000000) ≤ log ((11:ℝ)/60) := by
  have h := (Cert.log_box (x:=11/60) (l:=-(1696450/1000000)) (h:=-(1696449/1000000))
    (by decide +kernel)).1
  norm_num at h ⊢
  exact h

theorem k1_bound {x : ℝ} (hx : 1/2 ≤ x) (hu : x ≤ 169/270) :
    -log (1-x)-x ≤ x^2*k1 x := by
  have h : 0 ≤ margin (217/1000) (1112/1000) x := by
    refine margin_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ hx hu
    · unfold margin
      rw [show (1:ℝ)-1/2 = 1/2 by norm_num]
      linarith [log_half.1]
    · unfold margin
      rw [show (1:ℝ)-169/270 = 101/270 by norm_num]
      linarith [log_mid]
  unfold margin at h
  unfold k1
  linarith

theorem k2_bound {x : ℝ} (hx : 169/270 ≤ x) (hu : x ≤ 49/60) :
    -log (1-x)-x ≤ x^2*k2 x := by
  have h : 0 ≤ margin (913/1000-215/100*(169/270)) (215/100) x := by
    refine margin_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ hx hu
    · unfold margin
      rw [show (1:ℝ)-169/270 = 101/270 by norm_num]
      linarith [log_mid]
    · unfold margin
      rw [show (1:ℝ)-49/60 = 11/60 by norm_num]
      linarith [log_end]
  unfold margin at h
  unfold k2
  linarith
end Spectral
