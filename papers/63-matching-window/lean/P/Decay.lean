module
public import P.Push

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real
open scoped Classical ComplexConjugate
variable {F : Type} [Field F] [Fintype F] {l x y p : ℝ}

theorem diff_coef (u v : Dist F) (χ : CharF F) :
    coef (diff u v) χ = coef u χ * conj (coef v χ) := by
  have t (z : F) :
      ∑ i, (u.wt (i+z) : ℂ) * χ i = coef u χ * conj (χ z) := by
    rw [coef,← Equiv.sum_comp (Equiv.addRight z) (fun i => (u.wt i : ℂ)*χ i),sum_mul]
    refine sum_congr rfl fun i _ => ?_
    change _ = (u.wt (i+z) : ℂ) * χ (i+z) * conj (χ z)
    rw [χ.map_add_eq_mul,mul_assoc,mul_assoc,← χ.map_neg_eq_conj,← χ.map_add_eq_mul,
      add_neg_cancel,χ.map_zero_eq_one,mul_one]
  unfold coef; conv_lhs => simp only [diff,avg,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum,t]
  rw [map_sum,mul_sum]
  exact sum_congr rfl fun i _ => by
    rw [map_mul,Complex.conj_ofReal,coef]
    ring

theorem diff_decay {u v : Dist F} (h : DecayLaw l x u) (g : DecayLaw l y v) :
    DecayLaw l (x+y) (diff u v) := by
  intro χ
  rw [diff_coef,norm_mul,RCLike.norm_conj]
  exact (mul_le_mul (h χ) (g χ) (norm_nonneg _) (exp_pos _).le).trans_eq
    (by rw [← exp_add]; congr 1; ring)

theorem coin_decay (a : 0 ≤ p) (b : p ≤ 1) :
    DecayLaw (p*(1-p)) 1 (coin F p a b) := by
  intro χ
  have k : coef (coin F p a b) χ = 1-(p:ℂ)+(p:ℂ)*χ 1 := by
    simp [coef,coin,ind,add_mul,ite_mul,mul_ite,sum_add_distrib,apply_ite Complex.ofReal]
  rw [k,mul_one]
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [chord,pow_two (exp _),← exp_add]
  linarith only [add_one_le_exp (-(p*(1-p))*loss χ 1 + -(p*(1-p))*loss χ 1)]
