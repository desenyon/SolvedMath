module
public import E.Envelope

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Equiv Real
open scoped Classical

variable {F G I : Type} [Field F] [Fintype F] [AddCommGroup G] [Module F G] [Fintype G]
    [Fintype I] [DecidableEq I]

def pull (χ : CharF G) (v : G) : CharF F :=
  χ.compAddMonoidHom ⟨⟨fun a => a • v,zero_smul _ _⟩,fun a b => add_smul a b v⟩

def lin (v : I → G) (x : I → F) := ∑ i, x i • v i

omit [Fintype G] [Fintype F] [DecidableEq I] in
theorem lin_char (v : I → G) (x : I → F) (χ : CharF G) :
    χ (lin v x) = ∏ i, pull χ (v i) (x i) := by
  unfold lin
  induction (univ : Finset I) using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty,χ.map_zero_eq_one]
  | @insert i s h ih =>
    rw [sum_insert h,prod_insert h,χ.map_add_eq_mul,ih]
    rfl

def probe (p : I → Dist F) (v : I → G) (z : G) (χ : CharF G) :=
  avg (joint p) fun x => (χ (lin v x - z)).re

theorem probe_sum (p : I → Dist F) (v : I → G) (z : G) :
    ∑ χ, probe p v z χ = size G * pr (joint p) (fun x => lin v x = z) := by
  unfold probe
  rw [pr,← avg_mul,← avg_sum (joint p) univ (fun x (χ : CharF G) => (χ (lin v x - z)).re)]
  simp only [orth,sub_eq_zero]

omit [Fintype G] in
theorem probe_zero (p : I → Dist F) (v : I → G) (z : G) : probe p v z 0 = 1 := by
  simp [probe,AddChar.zero_apply]

theorem probe_norm (p : I → Dist F) (v : I → G) (z : G) (χ : CharF G) :
    |probe p v z χ| ≤ ∏ i, ‖coef (p i) (pull χ (v i))‖ := by
  have e : probe p v z χ = ((∏ i, coef (p i) (pull χ (v i))) * χ (-z)).re := by
    rw [probe,avg]
    simp only [coef,Fintype.prod_sum (κ:=fun _ : I => F)
      (fun i a => ((p i).wt a : ℂ) * pull χ (v i) a),Finset.sum_mul,Complex.re_sum]
    apply sum_congr rfl
    intro x _
    rw [prod_mul_distrib,← lin_char,← Complex.ofReal_prod,mul_assoc,← χ.map_add_eq_mul]
    simp only [joint,sub_eq_add_neg,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,neg_zero,_root_.add_zero]
  rw [e]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,χ.norm_apply,mul_one,norm_prod]

theorem coef_le {p : Dist F} (χ : CharF F) : ‖coef p χ‖ ≤ 1 := by
  apply (norm_sum_le _ _).trans
  simpa only [norm_mul,AddChar.norm_apply,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (p.pos _),mul_one] using p.total.le

theorem probe_bound (M : Mix F) (p : I → Dist F) (hp : ∀ i, Allowed M (p i))
    (v : I → G) (z : G) (χ : CharF G) :
    |probe p v z χ| ≤ exp (-(M.t * countHit v χ univ)) := by
  apply (probe_norm p v z χ).trans
  rw [countHit,mul_sum,← sum_neg_distrib,Real.exp_sum]
  suffices h : ∀ i, ‖coef (p i) (pull χ (v i))‖ ≤ exp (-(M.t * ind (χ (v i) ≠ 1))) by
    induction (univ : Finset I) using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi,prod_insert hi]
      exact mul_le_mul (h i) ih (prod_nonneg fun _ _ => norm_nonneg _) (exp_pos _).le
  intro i
  by_cases h : χ (v i) = 1
  · rw [no (not_not.mpr h),mul_zero,neg_zero,Real.exp_zero]
    exact coef_le _
  have ne : (pull χ (v i) : CharF F) ≠ 0 := by
    intro w
    have a := DFunLike.congr_fun w (1:F)
    change χ ((1:F) • v i) = 1 at a
    exact h (by simpa using a)
  rw [yes h,mul_one]
  exact ((hp i).2 _ ne).trans (by unfold Mix.rho; linarith [Real.add_one_le_exp (-M.t)])
