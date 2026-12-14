import Frontiers.Gauge
/-! The one-site estimate with the exact normalization in Section 3.
Coordinates outside the strict upper triangle may be set to zero. -/
noncomputable section
namespace Ice
open Real Finset MeasureTheory Torus
open scoped ComplexConjugate
variable {C : Type} [Fintype C] [LinearOrder C] (o : C)

def pin (y : {j : C // j ≠ o} → T) (c : C) := if h : c ≠ o then y ⟨c,h⟩ else 0

omit [Fintype C] in
lemma embed_shift (a : C × C) (x : C → T) (w : T) :
    embed a (fun j => x j + w) = embed a x := by
  have p := unit_product (unit_norm w)
  unfold embed;split
  · rw [unit_add,unit_add,map_mul,show unitZ (x a.1) * unitZ w *
      (conj (unitZ (x a.2)) * conj (unitZ w)) =
      unitZ (x a.1) * conj (unitZ (x a.2)) * (unitZ w * conj (unitZ w)) by ring,p,mul_one]
  rfl

theorem pinned_site (hq : 2 ≤ (Fintype.card C:ℝ)) {p : ℝ} (hp : 0 < p) (z : C × C → ℂ) :
    let q : ℝ := Fintype.card C
    (∫ y, exp (-p/(2*q^2)*dev z (pin o y))) ≤
      q^(q/2) / (2*π)^((q-1)/2) * p^(-(q-1)/2) * exp (multiB q/(1+p)) := by
  let q : ℝ := Fintype.card C
  have qp : 0 < q := by unfold q;linarith
  let t := p*(2/q)^2
  have tp : 0 < t := by unfold t;positivity
  let slice (x : C → T) (a : {j : C // j ≠ o}) := x a - x o
  let f (x : C → T) := exp (-t * dev z x/8)
  have g : (∫ x, f x) = ∫ y, exp (-p/(2*q^2)*dev z (pin o y)) := by
    apply haar_bridge f _ (pin o) slice
    · exact ((continuous_const.mul (dev_cont z)).div_const _).rexp
    · apply continuous_pi;intro c
      unfold pin;split
      · exact continuous_apply _
      exact continuous_const
    intro x y
    have e : x + pin o y = fun c => pin o (y + slice x) c + x o := by
      funext c;by_cases h : c ≠ o
      · simp [pin,h,slice];abel
      simp [not_ne_iff.mp h,pin]
    unfold f dev t
    rw [e];simp_rw [embed_shift]
    congr 1;ring
  have a := (any_site (by linarith : 1 ≤ (Fintype.card C:ℝ)) z tp).trans
    (exp_le_exp.mpr (rescale_site hq hp))
  change (∫ x, f x) ≤ exp (logCost (multiL q) (q-1) (multiB q) p) at a
  rw [g] at a
  refine a.trans_eq ?_
  rw [rpow_def_of_pos qp,rpow_def_of_pos (by positivity : 0 < 2*π),rpow_def_of_pos hp,
    ← exp_sub,← exp_add,← exp_add]
  unfold logCost multiL q;congr 1;ring
end Ice
