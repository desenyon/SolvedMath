module
public import E.Column

@[expose] public section
noncomputable section
namespace Expo
open Finset Real
open scoped Classical
variable {G I F : Type} [AddCommGroup G] [Fintype G] [Fintype I] [Nonempty I]
    [Field F] {e l d : ℝ}

theorem fourth_small (v : I → G) (P : I → I → I → Prop)
    (w : ∀ a b c d, v a+v b = v c+v d → P a b c) (small : ¬ size I^3 ≤ 16*triples P) :
    avg (fourier G) (fun χ => (power (flat I) v χ)^2) ≤
    1/2*(coll (flat I) v - 1/size I) + (16/size I^4)*triples P := by
  simp only [fourier_sum,flat_power,div_pow,← sum_div,fourth_eq,flat_coll]
  rw [div_right_comm,mul_div_cancel_left₀ _ (size_pos _).ne']
  have i := size_pos I
  rw [div_le_iff₀ (by positivity)]
  apply le_trans (energy_small v P w small)
  exact le_of_eq (by field_simp)

omit [AddCommGroup G] in
theorem coll_floor (v : I → G) : 1/size I ≤ coll (flat I) v := by
  rw [flat_coll]
  have p := size_pos I
  field_simp
  exact hits_floor v

theorem precise_mean (v : I → G) (s : Finset I) (h : Separate F v s)
    (he : 0 < e) (u : e < 1) (p : 0 < l) (hd : d < 1) :
    avg (fourier G) (doubleTerm l d v s) ≤
      exp (-(l*(1-d)*(1-e))*s.card) * coll (flat I) v + exp (-(e^2/8)*s.card) := by
  let c := exp (-(l*(1-d)*(1-e))*s.card)
  have z := sub_pos.mpr u
  have t := sub_pos.mpr hd
  have a (χ : CharF G) : doubleTerm l d v s χ ≤
      c * power (flat I) v χ + over e v s χ := by
    have b := atten_large he u.le
      (show 0 < l*(1-d)/(1-e) by positivity) v s χ
    rw [atten,div_mul_cancel₀ _ z.ne',show l*(1-d)/(1-e)*(1-e)^2 =
      l*(1-d)*(1-e) by field_simp] at b
    apply le_trans (mul_le_mul_of_nonneg_left b (power_nn (flat I) v χ))
    rw [mul_add,mul_comm _ (exp _)]
    exact add_le_add le_rfl (mul_le_of_le_one_left
      ((exp_pos _).le.trans (over_exp he u.le v s χ)) (power_le _ _ _))
  refine (avg_le (fourier G) a).trans ?_
  rw [avg_add,avg_mul,mean_power]
  apply add_le_add le_rfl
  rw [fourier_sum,div_le_iff₀ (size_pos G),mul_comm]
  exact over_sum _ _ h

theorem fourth_probe {x f u : ℝ} {b : Dist I} {w : I → ℝ} [Fintype F] [Module F G] [DecidableEq I]
    (a : Layer x l w b f u) (p : I → Dist F) (h : ∀ i, DecayLaw l (w i) (p i))
    (v : I → G) (z : G) :
    pr (joint p) (fun y => lin v y = z) ≤
      (1-f)*avg (fourier G) (fun χ => (power (flat I) v χ)^2) + f*coll b v + u := by
  simpa only [avg,mainTerm,atten,sum_empty,mul_zero,exp_zero,mul_one] using
    probe_cost a p h v z ∅ (le_refl (0:ℝ)) (fun _ h => (notMem_empty _ h).elim)
