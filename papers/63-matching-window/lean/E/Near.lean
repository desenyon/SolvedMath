module
public import E.Far

@[expose] public section
noncomputable section
namespace Expo
open Real
variable {x y v a b t r e d : ℝ} {j : ℕ}

theorem extraction (hx : 1000 ≤ x) (ht : x ≤ t) (hy : 0 ≤ y)
    (ha : x*y ≤ a) (hv : t*v = a) (hr : (1-v)^2 ≤ r)
    (hb : 0 ≤ b) (hu : b ≤ a)
    (cost : ∀ _ : y ≤ 1/2, j*y ≤ (a-(1-e)*b-(1/x^2)*a)*(1-y)) :
    exp (-a) ≤ (1-1/x^2)*((1-y)^j*exp (-((1-e)*b))) + 1/x^2*r + exp (1/x-t) ∨
    1/2 ≤ y ∧ exp (-a) ≤ 1/x^2*r + exp (1/x-t) := by
  have px : 0 < x := by linarith
  have pt : 0 < t := px.trans_le ht
  by_cases h : y ≤ 1/2
  swap
  · exact Or.inr ⟨(not_le.mp h).le,fallback hx ht (by nlinarith) hv hr⟩
  left
  have ep := exp_pos (-a)
  have y1 : 0 < 1-y := by linarith
  have pn : 0 ≤ 1-1/x^2 := by rw [sub_nonneg,div_le_iff₀ (by positivity)];nlinarith
  have p : exp (-a+(1/x^2)*a) ≤ (1-y)^j*exp (-((1-e)*b)) := by
    rw [← div_le_iff₀ (exp_pos _),← exp_sub]
    convert logarithmic hy h (cost h) using 2
    ring
  apply le_add_of_le_of_nonneg _ (exp_pos _).le
  by_cases u : v ≤ 1/2
  · have low : exp (-a) ≤ r := by
      have z : 0 ≤ v := nonneg_of_mul_nonneg_right (by rw [hv];exact hb.trans hu : 0 ≤ t*v) pt
      have w := logarithmic (j:=2) z u (b:=a) (by
        push_cast
        nlinarith only [hv,mul_le_mul_of_nonneg_left u (hb.trans hu),
          mul_le_mul_of_nonneg_right (hx.trans ht) z,z])
      exact w.trans hr
    have big := (exp_le_exp.mpr (show -a ≤ -a+(1/x^2)*a by
      have := hb.trans hu
      exact le_add_of_nonneg_right (by positivity))).trans p
    linarith only [mul_le_mul_of_nonneg_left big pn,
      mul_le_mul_of_nonneg_left low (show 0 ≤ 1/x^2 by positivity)]
  apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) ((sq_nonneg _).trans hr))
  apply le_trans _ (mul_le_mul_of_nonneg_left p pn)
  rw [exp_add,mul_left_comm (1-1/x^2)]
  apply le_mul_of_one_le_right ep.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) pn)
  have z : 2 ≤ a := by nlinarith
  have q : 1/2 ≤ 1-1/x^2 := by
    have g : 1/x^2 ≤ 1/2 := by rw [div_le_iff₀ (by positivity)];nlinarith
    linarith
  have g := mul_le_mul q z (by linarith) pn
  linarith only [mul_le_mul_of_nonneg_left g (show 0 ≤ 1/x^2 by positivity)]
