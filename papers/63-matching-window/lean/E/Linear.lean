module
public import E.Pivot

@[expose] public section
noncomputable section
namespace Expo
open Finset Real
open scoped Classical

theorem discount {a u : ℝ} (h : 0 ≤ a) (m : a ≤ u) :
    exp (-a) ≤ 1-(1-u)*a := by
  have g : 0 ≤ 1-(1-u)*a := by nlinarith [sq_nonneg (a-1)]
  rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp a) g)
  linarith only [mul_nonneg h (sub_nonneg.mpr m),mul_nonneg (h.trans m) (sq_nonneg a)]

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] [Nonempty I]
    {r l e u : ℝ}

def doubleTerm (l e : ℝ) (v : I → G) (s : Finset I) (χ : CharF G) :=
  power (flat I) v χ * atten l e v s χ

theorem double_estimate (v : I → G) (S : Finset I) (p : G → I)
    (hp : ∀ i ∈ S, ∀ a b, v b = v a + v i → p (v a) = i ∨ p (v b) = i)
    (hr : 0 < r) (hs : r^2 = S.card)
    (hl : 0 < l) (he : 0 ≤ e) (le : e ≤ 1) (hu : 2*l*S.card ≤ u) (us : u ≤ 1) :
    avg (fourier G) (doubleTerm l e v S) ≤
      (1 - (1-u)*(l*(1-e))*((S.card:ℝ)-2*r)) * coll (flat I) v := by
  let d := (1-u)*(l*(1-e))
  let P := power (flat I) v
  let b (χ : CharF G) := ∑ i ∈ S, (χ (v i)).re
  have dn : 0 ≤ d := mul_nonneg (by linarith) (mul_nonneg hl.le (by linarith))
  have f (χ : CharF G) :
      doubleTerm l e v S χ ≤ P χ - (d*S.card)*P χ + d*(P χ*b χ) := by
    have n := sum_nonneg (s:=S) fun i _ => loss_nn χ (v i)
    have t := sum_le_sum (s:=S) fun i _ => loss_le χ (v i)
    rw [sum_const,nsmul_eq_mul] at t
    have a : l*(1-e)*(∑ i ∈ S, loss χ (v i)) ≤ u := by
      linarith only [mul_le_mul_of_nonneg_left t hl.le,hu,mul_nonneg (mul_nonneg hl.le he) n]
    rw [doubleTerm,atten,neg_mul]
    have c := discount (mul_nonneg (mul_nonneg hl.le (sub_nonneg.mpr le)) n) a
    apply le_trans (mul_le_mul_of_nonneg_left c (power_nn _ _ _))
    simp only [loss,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,b,P,d]
    exact le_of_eq (by ring)
  refine (avg_le (fourier G) f).trans ?_
  rw [avg_add,avg_sub,avg_mul,avg_mul,show P = power (flat I) v by rfl,mean_power]
  have h := mul_le_mul_of_nonneg_left (cost_cos v S p hp hr hs) dn
  unfold d b at *
  linarith only [h]
