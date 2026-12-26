module
public import K.Kraus
@[expose] public section
noncomputable section
namespace Shift
open QP Slice Matrix Finset
open scoped ComplexOrder

def small : Hom 4 := ((1:ℂ)/3) • A
def move : Sq 4 := (↑(Real.sqrt (10/3)):ℂ) • Q

theorem small_good : Hered small := scale_good A_good (by rw [show (1:ℂ)/3 = ↑((1:ℝ)/3) by push_cast; rfl]; exact_mod_cast (show (0:ℝ) ≤ 1/3 by norm_num))

theorem marg_a (i j : J) :
    ∑ a, coeff small a a i j = if i=j then 1 else 0 := by
  change ∑ a, (1/3:ℂ)*coeff A a a i j = _
  simp only [A_entry,(support _ _ _).1]
  by_cases e : i=j
  · subst j
    fin_cases i <;> norm_num [Fin.sum_univ_succ]
  · simp [e]

theorem small_bst : bistochastic small := by
  have hs : Positive small := fun X h => (A_pos X h).smul (show (0:ℂ) ≤ 1/3 by rw [show (1:ℂ)/3 = ↑((1:ℝ)/3) by push_cast; rfl]; exact_mod_cast (show (0:ℝ) ≤ 1/3 by norm_num))
  apply marginal hs marg_a
  intro a b
  rw [←marg_a a b]
  apply sum_congr rfl
  intro i _
  change (1/3:ℂ)*coeff A a b i i = (1/3:ℂ)*coeff A i i a b
  rw [A_entry,A_entry,(support i a b).2.1]

def noncentral (B : Hom 4) (M : Sq 4) : ℂ :=
  ∑ k : Fin 5, (wedge (coeff B) (coeff (sand M))).coeff k.val / (k.val.factorial:ℂ)

theorem shift_formula (z : ℂ) :
    Polynomial.eval z (wedge (coeff small) (coeff (sand move))) =
      (184 - 400*z + 400*z^2)/81 := by
  rw [wedge_eval,move,mul_sand _ (by norm_num : (0:ℝ) ≤ 10/3)]
  have e : family (coeff small) (coeff ((↑((10:ℝ)/3):ℂ) • sand Q)) z =
      coeff ((1/3:ℂ) • (base 0 + (10*z) • sand Q)) := by
    funext a b i j
    change (1/3:ℂ) * coeff A a b i j + z * ((↑((10:ℝ)/3):ℂ) * coeff (sand Q) a b i j) =
      1/3 * (coeff (base 0) a b i j + 10*z * coeff (sand Q) a b i j)
    rw [A_entry,base_entry]
    push_cast
    ring
  rw [e,gm_scale]
  change (1/3:ℂ)^4 * gamma (family (coeff (base 0)) (coeff (sand Q)) (10*z)) = _
  rw [formula]
  unfold value
  ring

open Polynomial in
theorem shift_value : noncentral small move = -16/81 := by
  have h : wedge (QP.coeff small) (QP.coeff (sand move)) =
      C (184/81:ℂ) + C (-400/81:ℂ)*X + C (400/81:ℂ)*X^2 := by
    apply Polynomial.eq_of_infinite_eval_eq
    convert (Set.infinite_univ : (Set.univ : Set ℂ).Infinite) using 1
    ext z
    simp [shift_formula]
    ring
  unfold noncentral
  rw [h]
  norm_num [Fin.sum_univ_succ,Polynomial.coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,
    coeff_C,Nat.factorial]

theorem shift_failure : ∃ B : Hom 4, bistochastic B ∧ Hered B ∧
    0 < gamma (coeff B) ∧ ∃ M : Sq 4, noncentral B M < 0 := by
  refine ⟨small,small_bst,small_good,?_,move,?_⟩
  · rw [small,gm_scale,A_value]; norm_num
  · rw [shift_value]; norm_num
end Shift
