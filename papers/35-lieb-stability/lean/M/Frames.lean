module
public import M.Upper

@[expose] public section
noncomputable section
namespace Modulus
open Equiv Finset Matrix RCLike Sum
open scoped ComplexConjugate ComplexOrder
variable {𝕜 : Type} [RCLike 𝕜] {I J : Type} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {r : ℕ}

def cycleData (𝕜 J : Type) [RCLike 𝕜] (r : ℕ) : Prop :=
  ∃ (ω : 𝕜) (τ : Perm J) (a : J → 𝕜),
    (∀ m : ℕ, 0 < m → m < r → ω^m ≠ 1) ∧ ‖ω‖ = 1 ∧ box 1 a ∧
    (∃ j, ‖a j‖ = 1) ∧ ∀ j, a (τ j) = ω * a j

def arc (a : J → 𝕜) (t : ℝ) (j : J) (b : Bool) : 𝕜 :=
  if b then (t : 𝕜) * a j else (Real.sqrt (1 - (t * ‖a j‖)^2) : ℝ)

omit [Fintype J] [DecidableEq J] in
theorem arc_phase {a : J → 𝕜} {ω : 𝕜} {τ : Perm J}
    (hw : ‖ω‖ = 1) (ha : ∀ j, a (τ j) = ω * a j) (t : ℝ) (j : J) (b : Bool) :
    arc a t (τ j) b = ω^(if b then 1 else 0 : ℕ) * arc a t j b := by
  cases b <;> simp [arc,ha,norm_mul,hw,mul_left_comm]

omit [Fintype J] [DecidableEq J] in
theorem arc_le {a : J → 𝕜} (ha : box 1 a) {t : ℝ} (ht : 0 ≤ t) (j : J)
    (b : Bool) : ‖arc a t j b‖ ≤ t^(if b then 1 else 0 : ℕ) := by
  cases b
  · simp only [arc,Bool.false_eq_true,ite_false,norm_ofReal,abs_of_nonneg (Real.sqrt_nonneg _),
      pow_zero]
    exact Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
  · simp only [arc,ite_true,norm_mul,norm_ofReal,abs_of_nonneg ht,pow_one]
    exact mul_le_of_le_one_right ht (ha j)

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem arc_unit (I : Type) {a : J → 𝕜} (ha : box 1 a) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    unitRows (spine I (arc a t)) := by
  rintro (i|j)
  · simp [gram_apply,spine]
  have h : 0 ≤ 1 - (t * ‖a j‖)^2 :=
    sub_nonneg.mpr (pow_le_one₀ (by positivity) ((mul_le_of_le_one_right ht (ha j)).trans ht'))
  rw [gram_apply,Fintype.sum_bool]
  change conj (arc a t j true) * arc a t j true + conj (arc a t j false) * arc a t j false = 1
  simp only [RCLike.conj_mul,←ofReal_pow,arc,ite_true,Bool.false_eq_true,ite_false,
    norm_mul,norm_ofReal,abs_of_nonneg ht,abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt h,←ofReal_add,add_sub_cancel,ofReal_one]

omit [DecidableEq I] [DecidableEq J] in
theorem arc_mass (i : I) {a : J → 𝕜} {j : J} (hj : ‖a j‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    t^2 ≤ mass ((gram (spine I (arc a t))).submatrix inl inr) := by
  let X := (gram (spine I (arc a t))).submatrix inl inr
  have h : ‖X i j‖ ^ 2 = t^2 := by
    simp [X,gram_apply,spine,arc,norm_mul,hj,abs_of_nonneg ht]
  rw [← h]
  exact (single_le_sum (f:=fun k => ‖X i k‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans
    (single_le_sum (f:=fun l => ∑ k, ‖X l k‖ ^ 2)
      (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)) (mem_univ i))

omit [DecidableEq I] in
theorem gram_psd (u : I → Bool → 𝕜) : (gram u).PosSemidef :=
  posSemidef_conjTranspose_mul_self (Matrix.of u)ᵀ

end Modulus
