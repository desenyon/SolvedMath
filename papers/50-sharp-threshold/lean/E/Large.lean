module
public import E.Flat
public import E.Deletion

@[expose] public section
noncomputable section
namespace Expo
open Finset Real
open scoped Classical
variable {G I F : Type} [AddCommGroup G] [Fintype G] [Fintype I] [Nonempty I]
    [Field F] {e l : ℝ}

def mainTerm (l e : ℝ) (v : I → G) (s : Finset I) (χ : CharF G) :=
  (power (flat I) v χ)^2 * atten l e v s χ

theorem fourth_mean (v : I → G) (P : I → I → I → Prop)
    (w : ∀ a b c d, v a+v b = v c+v d → P a b c) :
    avg (fourier G) (fun χ => (power (flat I) v χ)^2) ≤
    coll (flat I) v - 1/size I + (16/size I^4)*triples P := by
  simp only [fourier_sum,flat_power,div_pow,← sum_div,fourth_eq,flat_coll]
  rw [div_right_comm,mul_div_cancel_left₀ _ (size_pos _).ne']
  have i := size_pos I
  rw [div_le_iff₀ (by positivity)]
  apply le_trans (energy_cut v P w)
  exact le_of_eq (by field_simp)

theorem large_mean (v : I → G) (P : I → I → I → Prop)
    (w : ∀ a b c d, v a+v b = v c+v d → P a b c)
    (s : Finset I) (h : Separate F v s) (he : 0 < e) (u : e ≤ 1) (p : 0 < l) :
    avg (fourier G) (mainTerm l e v s) ≤
      exp (-(l*(1-e)^2)*s.card) * (coll (flat I) v - 1/size I) +
      (16/size I^4)*triples P + exp (-(e^2/8)*s.card) := by
  let c := exp (-(l*(1-e)^2)*s.card)
  have cn : 0 ≤ c := (exp_pos _).le
  have cu : c ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))
  have a (χ : CharF G) : mainTerm l e v s χ ≤
      c * (power (flat I) v χ)^2 + over e v s χ := by
    apply le_trans (mul_le_mul_of_nonneg_left (atten_large he u p v s χ) (sq_nonneg _))
    rw [mul_add,mul_comm _ (exp _)]
    exact add_le_add le_rfl (mul_le_of_le_one_left
      ((exp_pos _).le.trans (over_exp he u v s χ))
      (pow_le_one₀ (power_nn _ _ _) (power_le _ _ _)))
  refine (avg_le (fourier G) a).trans ?_
  rw [avg_add,avg_mul]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left (fourth_mean v P w) cn).trans
    rw [mul_add]
    have z : 0 ≤ triples P :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _
    exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) cu)
  rw [fourier_sum,div_le_iff₀ (size_pos G),mul_comm]
  exact over_sum _ _ h

variable [Fintype F] {n m k : ℕ} [NeZero n]

theorem large_rect {A : Arr F n m} (h : ¬Bad A) (d : m+(k+1)=n)
    (he : 0 < e) (u : e ≤ 1) (p : 0 < l) :
    ∃ s : Finset (Fin n), avg (fourier _) (mainTerm l e (feat A) s) ≤
      exp (-(l*(1-e)^2)*(k+1:ℝ)) * (coll (flat _) (feat A) - 1/n) +
      (16/(n:ℝ)^4)*triples (extra A) + exp (-(e^2/8)*(k+1:ℝ)) := by
  obtain ⟨s,t,b⟩ := pivot_sep h d
  have w := large_mean (feat A) (extra A) (fun _ _ _ j eq => ⟨j,eq⟩) s b he u p
  refine ⟨s,?_⟩
  simpa only [t,Nat.cast_add,Nat.cast_one,show size (Fin n) = (n:ℝ) by simp [size]] using w
