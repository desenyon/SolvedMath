module
public import E.Rect

@[expose] public section
noncomputable section
namespace Expo
open Finset Real
open scoped Classical
variable {F I : Type} [Field F] [Fintype F] [Fintype I] [DecidableEq I]
    (M : Mix F)

def gap (t : ℝ) (k : ℕ) := if k = 0 then t/(2+t) else damp t k

omit [Field F] [Fintype F] in
theorem gap_pos (k : ℕ) : 0 < gap M.t k := by
  have a := M.pos
  unfold gap damp
  split
  · positivity
  rename_i e
  have : 0 < k := Nat.pos_of_ne_zero e
  positivity

omit [Field F] [Fintype F] in
theorem gap_le (k : ℕ) : gap M.t k ≤ 1 := by
  have a := M.pos
  unfold gap damp
  split <;> rw [div_le_iff₀ (by positivity)] <;> nlinarith [mul_nonneg a.le (Nat.cast_nonneg (α:=ℝ) k)]

def supportN (v : I → F) := ∑ i, ind (v i ≠ 0)

theorem scalar_probe (p : I → Dist F) (hp : ∀ i, Allowed M (p i))
    (v : I → F) (z : F) (χ : CharF F) (ne : χ ≠ 0) :
    |probe p v z χ| ≤ exp (-(M.t * supportN v)) := by
  apply (probe_norm p v z χ).trans
  rw [supportN,mul_sum,← sum_neg_distrib,Real.exp_sum]
  suffices h : ∀ i, ‖coef (p i) (pull χ (v i))‖ ≤ exp (-(M.t * ind (v i ≠ 0))) by
    induction (univ : Finset I) using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi,prod_insert hi]
      exact mul_le_mul (h i) ih (prod_nonneg fun _ _ => norm_nonneg _) (exp_pos _).le
  intro i
  by_cases h : v i = 0
  · rw [no (not_not.mpr h),mul_zero,neg_zero,Real.exp_zero]
    exact coef_le _
  have w : (pull χ (v i) : CharF F) ≠ 0 := by
    intro e
    apply ne
    apply AddChar.ext
    intro a
    have y := DFunLike.congr_fun e (a/v i)
    change χ (a/v i * v i) = 1 at y
    rw [div_mul_cancel₀ _ h] at y
    exact y
  rw [yes h,mul_one]
  exact ((hp i).2 _ w).trans (by unfold Mix.rho; linarith [Real.add_one_le_exp (-M.t)])

variable [Nonempty I]
theorem scalar_amp (p : I → Dist F) (hp : ∀ i, Allowed M (p i)) (v : I → F)
    (z : F) (χ : CharF F) (ne : χ ≠ 0) (hl : 16 ≤ M.t * size I)
    (a : 1 ≤ supportN v) :
    size I^2 * |probe p v z χ| ≤
      (1-gap M.t 0) * amp v χ + size I^2 * remErr M.t (size I) := by
  have h : countHit v χ univ ≤ supportN v :=
    sum_le_sum fun i _ => ind_mono fun d b => d (by rw [b,χ.map_zero_eq_one])
  have u := amp_lower v χ
  have q := envelope M.pos (size_pos I) hl zero_le_one a (le_refl (1:ℝ))
    (show size I - 2 * supportN v ≤ ‖∑ i, χ (v i)‖ by linarith)
  apply (mul_le_mul_of_nonneg_left (scalar_probe M p hp v z χ ne) (sq_nonneg _)).trans
  apply q.trans_eq
  simp only [gap,↓reduceIte,amp,remErr,mul_one]
  ring

theorem scalar_cost (p : I → Dist F) (hp : ∀ i, Allowed M (p i)) (v : I → F)
    (z : F) (hl : 16 ≤ M.t * size I) (a : 1 ≤ supportN v) :
    size I^2 * |pr (joint p) (fun x => lin v x = z) - 1/size F| ≤
      (1-gap M.t 0) * (hits v - size I^2/size F) + size I^2 * remErr M.t (size I) := by
  let f (χ : CharF F) := probe p v z χ - ind (χ=0)
  have b (χ : CharF F) : size I^2 * |f χ| ≤
      (1-gap M.t 0) * (amp v χ - size I^2 * ind (χ=0)) + size I^2 * remErr M.t (size I) := by
    by_cases ne : χ=0
    · subst χ
      have g : amp v 0 = size I^2 := by simp [amp,size,AddChar.zero_apply]
      simp [f,g,probe_zero]
      unfold remErr
      positivity
    simp only [f,no ne,mul_zero,sub_zero]
    exact scalar_amp M p hp v z χ ne hl a
  have e : ∑ χ : CharF F, ind (χ=0) = 1 := by simp [ind]
  have w := sum_le_sum (s:=univ) fun χ _ => b χ
  rw [← mul_sum] at w
  have w := (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs f univ) (sq_nonneg (size I))).trans w
  unfold f at w
  rw [sum_sub_distrib,probe_sum,e,sum_add_distrib,← mul_sum,sum_sub_distrib,amp_sum,
    ← mul_sum,e,sum_const,card_univ,nsmul_eq_mul,AddChar.card_eq] at w
  have r := size_pos F
  apply le_of_mul_le_mul_left _ r
  rw [mul_left_comm,← abs_of_pos r,← abs_mul,mul_sub,abs_of_pos r,mul_one_div_cancel r.ne']
  apply w.trans_eq
  change _ + size F * _ = _
  field_simp
