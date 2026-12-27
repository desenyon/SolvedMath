module
public import M.Line

@[expose] public section
noncomputable section
namespace Transposition
open Real Finset MeasureTheory Modulus

variable {I : Type} [Fintype I] (A B : I → ℂ)
abbrev Live := {i : I // A i ≠ 0}
def zeroAt (i : Live A) := -B i / A i
def leading := (∏ i : Live A, A i) * ∏ i : {j : I // ¬ A j ≠ 0}, B i
def parts (z : ℂ) (i : I) := ‖A i*z+B i‖^2
def deleted [DecidableEq I] (z : ℂ) := ∑ i, ‖A i‖^2 * ∏ j : {j : I // j ≠ i}, parts A B z j

omit [Fintype I] in
theorem linear_eq (z : ℂ) (i : Live A) :
    A i*z + B i = A i*(z-zeroAt A B i) := by
  have hi := i.property
  unfold zeroAt; field_simp; ring

theorem parts_eq (z : ℂ) :
    ∏ i, parts A B z i = ‖leading A B‖^2 * ‖roots (zeroAt A B) z‖^2 := by
  have e : ∏ i, (A i*z + B i) = leading A B * roots (zeroAt A B) z := by
    rw [←Fintype.prod_subtype_mul_prod_subtype (fun i => A i ≠ 0)]
    have u (i : {i : I // ¬ A i ≠ 0}) : A i*z+B i = B i := by
      rw [not_not.mp i.property,zero_mul,zero_add]
    simp_rw [linear_eq A B z,u]
    rw [prod_mul_distrib,leading,roots]; ring
  unfold parts
  rw [prod_pow,←norm_prod,e,norm_mul,mul_pow]

variable [DecidableEq I]

theorem deleted_eq (z : ℂ) (hd : ∀ i, 0 < gaps (zeroAt A B) z i) :
    deleted A B z = (∏ i, parts A B z i) * ∑ i, 1 / gaps (zeroAt A B) z i := by
  classical
  unfold deleted
  rw [←Fintype.sum_subtype_add_sum_subtype (fun i => A i ≠ 0)]
  have hz : (∑ i : {i : I // ¬ A i ≠ 0}, ‖A i‖^2 *
      ∏ j : {j : I // j ≠ i.val}, parts A B z j) = 0 := by
    exact sum_eq_zero (fun i _ => by simp [not_not.mp i.property])
  rw [hz,add_zero,mul_sum]
  apply sum_congr rfl
  intro i _
  have e : parts A B z i = ‖A i‖^2 * gaps (zeroAt A B) z i := by
    rw [parts,linear_eq A B z i,norm_mul,mul_pow]; rfl
  rw [←mul_prod_erase univ (parts A B z) (mem_univ i.val),e,
    prod_subtype _ (show ∀ j : I, j ∈ univ.erase i.val ↔ j ≠ i.val by simp)]
  have := hd i
  field_simp

theorem affine_bound {k n : ℕ} (h : Fintype.card I ≤ n) (hk : 1 ≤ k)
    (hkn : k ≤ n) (hs : 10 * exp (22*k) ≤ rate n k) :
    (∫ z, deleted A B z ∂circular) ≤ rate n k * ∫ z, ‖z‖^2 * ∏ i, parts A B z i ∂circular := by
  have hr : 0 ≤ rate n k := le_trans (by positivity) hs
  by_cases hi : Integrable (deleted A B) circular
  case neg =>
    rw [integral_undef hi]
    apply mul_nonneg hr
    exact integral_nonneg fun z => mul_nonneg (sq_nonneg _) (prod_nonneg fun _ _ => sq_nonneg _)
  have h₁ := (root_bound (zeroAt A B) ((Fintype.card_subtype_le _).trans h) hk hkn hs).scale
    (sq_nonneg ‖leading A B‖)
  rw [circular_integral,circular_integral]
  apply Bound.integral _ ((circular_int _).mp hi)
  apply h₁.mono
  · filter_upwards [gaps_ae (zeroAt A B)] with z hd
    rw [smul_eq_mul,deleted_eq _ _ z hd,parts_eq,mass]
    exact le_of_eq (by ring)
  · have e (z : ℂ) : bell z • (‖z‖^2 * ∏ i, parts A B z i) =
        ‖leading A B‖^2 * mass (marked (roots (zeroAt A B))) z := by
      rw [smul_eq_mul,parts_eq,mass,marked,norm_mul,mul_pow]; ring
    simp_rw [e]
    rw [integral_const_mul,energy]
    exact le_of_eq (by ring)

end Transposition
