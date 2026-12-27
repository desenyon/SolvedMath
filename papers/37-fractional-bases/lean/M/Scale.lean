module
public import M.Matrix
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section
noncomputable section
namespace Bases
open Modulus Equiv
open Matrix Finset
open scoped ComplexConjugate ComplexOrder

variable {K D : Type} [Fintype K] [DecidableEq K] [Fintype D]

omit [Fintype K] [DecidableEq K] in
theorem gram_diag (V : K → D → ℂ) (i : K) : (gram V i i).re = ∑ d, ‖V i d‖ ^ 2 :=
  dot_norm (V i)

omit [Fintype K] [DecidableEq K] in
theorem diagonal_real (W : K → D → ℂ) (i : K) :
    gram W i i = ((gram W i i).re:ℂ) := by
  rw [gram_diag,gram_apply,Complex.ofReal_sum]
  exact sum_congr rfl fun _ _ => by rw [mul_comm,Complex.mul_conj,Complex.sq_norm]

omit [Fintype K] [DecidableEq K] in
theorem zero_column {V : K → D → ℂ} {i : K} (hi : ¬ 0 < (gram V i i).re) (j : K) :
    gram V j i = 0 := by
  rw [gram_diag] at hi
  have h : ∑ d, ‖V i d‖^2 = 0 :=
    le_antisymm (not_lt.mp hi) (sum_nonneg fun d _ => sq_nonneg _)
  have hz (d : D) : V i d = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h d (mem_univ _)))
  simp [hz]

theorem permanent_zero_col {R : Type} [CommSemiring R] {M : Matrix K K R} (i : K)
    (h : ∀ j, M j i = 0) : M.permanent = 0 := by
  rw [permanent]
  exact sum_eq_zero (fun σ _ => prod_eq_zero (mem_univ i) (h (σ i)))

theorem permanent_scale {R : Type} [CommSemiring R] {A B : Matrix K K R} (r : K → R)
    (he : ∀ i j, B i j = (r i * r j) * A i j) :
    B.permanent = (∏ i, r i)^2 * A.permanent := by
  rw [permanent,permanent,mul_sum]
  apply sum_congr rfl
  intro σ _
  simp only [he,prod_mul_distrib,Equiv.prod_comp σ r,sq]

def stretch (V : K → D → ℂ) (r : K → ℝ) (i : K) (d : D) := (r i:ℂ) * V i d

omit [Fintype K] [DecidableEq K] in
theorem stretched (V : K → D → ℂ) (r : K → ℝ) (i j : K) :
    gram (stretch V r) i j = ((r i:ℂ)*r j) * gram V i j := by
  simp only [gram_apply,stretch,map_mul,Complex.conj_ofReal,mul_sum]
  apply sum_congr rfl
  intro d _
  ring

variable {H T : Type} [Fintype H] [Fintype T] {A : Matrix K K ℂ} {c : H → Perm K}
  {B : T → Finset K} {w : T → ℝ} {α : ℝ} {p : ℕ}

omit [DecidableEq K] in
theorem abs_scale (V : K → D → ℂ) {r : K → ℝ} (hr : ∀ i, 0 < r i) (c : H → Perm K) :
    absSum (gram (stretch V r)) c = (∏ i, r i)^2 * absSum (gram V) c := by
  simp only [absSum,stretched,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (hr _),prod_mul_distrib,Equiv.prod_comp,sq,mul_sum]

theorem scale_to_unit {V : K → K → ℂ} (h : ∀ i, 0 < (gram V i i).re) (c : H → Perm K) :
    ∃ U : K → K → ℂ, (∀ i, normalized (U i)) ∧
      (gram V).permanent.re = diagMass (gram V) * (gram U).permanent.re ∧
      absSum (gram V) c = diagMass (gram V) * absSum (gram U) c := by
  let r := fun k => (Real.sqrt (gram V k k).re)⁻¹
  have hr (k) : 0 < r k := inv_pos.mpr (Real.sqrt_pos.mpr (h k))
  have e (k) : r k * r k * (gram V k k).re = 1 := by
    unfold r
    rw [←mul_inv,Real.mul_self_sqrt (h k).le,inv_mul_cancel₀ (h k).ne']
  have he : diagMass (gram V) * (∏ i, r i)^2 = 1 := by
    rw [mul_comm,diagMass,sq,←prod_mul_distrib,←prod_mul_distrib]
    exact prod_eq_one fun i _ => e i
  refine ⟨stretch V r,?_,?_,?_⟩
  · intro k
    change gram (stretch V r) k k = 1
    rw [stretched,diagonal_real V]
    exact_mod_cast e k
  · rw [permanent_scale _ (stretched V r),←Complex.ofReal_prod,←Complex.ofReal_pow,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,←mul_assoc,he,one_mul]
  · rw [abs_scale V hr,←mul_assoc,he,one_mul]

theorem unit_lower (hp : Good p) {V : K → K → ℂ} (hu : ∀ i, normalized (V i)) :
    1 ≤ (gram V).permanent.re := by
  cases isEmpty_or_nonempty K with
  | inl h => simp [permanent_isEmpty]
  | inr h =>
    obtain ⟨h0,h1⟩ := row_power hp hu
    have hh : 1 ≤ ∏ i, ∑ j, overlap (V i) (V j)^p := by
      rw [←prod_const_one (s:=univ (α:=K))]; apply Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
      intro i _
      apply le_trans _ (single_le_sum (f:=fun j => overlap (V i) (V j)^p)
        (fun j _ => pow_nonneg (nn _ _) _) (mem_univ i))
      rw [overlap,show dot (V i) (V i) = 1 from hu i,norm_one,one_pow]
    nlinarith [hh.trans h1]

end Bases
