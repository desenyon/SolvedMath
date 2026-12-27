module
public import M.Price
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section
noncomputable section
namespace Spectral
open Real
set_option maxHeartbeats 1500000

theorem chord {x : ℝ} (hx : 0 ≤ x) (ex : x ≤ 1) (z : ℝ) :
    exp (z*x) ≤ x*exp z+(1-x) := by
  have h := convexOn_exp.2 (Set.mem_univ z) (Set.mem_univ 0)
    hx (sub_nonneg.mpr ex) (by ring)
  simpa [smul_eq_mul,mul_comm x z] using h

theorem chord2 {x : ℝ} (hx : 0 ≤ x) (ex : x ≤ 1) {z : ℝ} (hz : 0 ≤ z) :
    1-exp (-z*x) ≤ x^2*(1-exp (-z))+z*x*(1-x) := by
  let f (t : ℝ) := exp (-t*x)-x^2*exp (-t)+t*x*(1-x)
  let d (t : ℝ) := x*(x*exp (-t)+(1-x)-exp (-t*x))
  have h : f 0 ≤ f z := by
    apply mono_span (d:=d) hz
    · intro t _
      have i := hasDerivAt_id' t
      convert (((i.neg.mul_const x).exp.sub (i.neg.exp.const_mul (x^2))).add
        ((i.mul_const x).mul_const (1-x))) using 1
      dsimp [d]
      ring
    · intro t _
      exact mul_nonneg hx (sub_nonneg.mpr (chord hx ex (-t)))
  simp [f] at h
  rw [neg_mul]
  linarith

def cost (B V : ℝ) := -log (1-V)/B

theorem exp_bound {B V τ d : ℝ} (hB : 0 ≤ B) (hV : V < 1)
    (hVB : V ≤ B) (ht : 0 ≤ τ) (hd : τ ≤ d)
    (small : 0 < V → 0 < τ → τ < B →
      ∃ A Q, Price B V A Q ∧ τ*Q*(B-τ) ≤ d-τ+A*τ) :
    1-exp (-cost B V*τ) ≤ d := by
  rcases le_or_gt V 0 with hv|hv
  · have h : cost B V ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (log_nonneg (by linarith))) hB
    have a : 1 ≤ exp (-cost B V*τ) :=
      one_le_exp_iff.mpr (mul_nonneg (neg_nonneg.mpr h) ht)
    linarith
  have bp := hv.trans_le hVB
  have hv' := sub_pos.mpr hV
  have eq : -cost B V*B = log (1-V) := by unfold cost;field_simp
  rcases ht.eq_or_lt with h0|pt
  · subst τ;simpa using hd
  rcases lt_or_ge τ B with h|h
  · obtain ⟨A,Q,⟨a,q⟩,e⟩ := small hv pt h
    have k := chord2 (div_nonneg ht hB) ((div_le_one bp).mpr h.le)
      (neg_nonneg.mpr (log_nonpos hv'.le (by linarith)))
    rw [neg_neg,exp_log hv',show log (1-V)*(τ/B) = -cost B V*τ by
      unfold cost;field_simp] at k
    refine k.trans ?_
    field_simp
    linarith only [mul_le_mul_of_nonneg_right q (show 0 ≤ τ*(B-τ) from
      mul_nonneg ht (sub_nonneg.mpr h.le)),mul_le_mul_of_nonneg_left a
        (show 0 ≤ τ*B by positivity),mul_le_mul_of_nonneg_left e (sq_nonneg B)]
  · have k := chord (div_nonneg hB ht) ((div_le_one pt).mpr h) (-cost B V*τ)
    rw [show -cost B V*τ*(B/τ) = -cost B V*B by field_simp,eq,exp_log hv'] at k
    field_simp at k
    apply le_of_mul_le_mul_left _ bp
    rw [neg_mul,mul_comm (cost B V) τ]
    nlinarith only [k,mul_le_mul_of_nonneg_right hVB ht,mul_le_mul_of_nonneg_left hd hB]

theorem cost_bound {B V : ℝ} (hB : 0 ≤ B) (hV : V < 1) (hVB : V ≤ B) :
    exp (-cost B V*B) ≤ 1-V := by
  rcases hB.eq_or_lt with h|h
  · subst B;simp;linarith
  rw [show -cost B V*B = log (1-V) by unfold cost;field_simp,exp_log (by linarith)]
end Spectral
