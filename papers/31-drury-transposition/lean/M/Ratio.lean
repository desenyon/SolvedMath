module
public import M.Gram

@[expose] public section
noncomputable section
namespace Transposition
open Real Finset Matrix Modulus MeasureTheory
open scoped ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I]

def omitTwo {R : Type} (A : Matrix (Option I) (Option I) R) (i : I) :=
  A.submatrix (fun j : {j // j ≠ i} => some j.val) (fun j : {j // j ≠ i} => some j.val)

def selected (A : Matrix (Option I) (Option I) ℂ) : ℝ :=
  ∑ i, ‖A none (some i)‖^2 * (omitTwo A i).permanent.re

def realSelected (A : Matrix (Option I) (Option I) ℝ) : ℝ :=
  ∑ i, A none (some i)^2 * (omitTwo A i).permanent

def complexScores (n : ℕ) : Set ℝ :=
  {x | ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (A : Matrix (Option J) (Option J) ℂ),
     Fintype.card J + 1 = n ∧ A.PosSemidef ∧ (∀ i, 0 < (A i i).re) ∧
     x = selected A / A.permanent.re}

def realScores (n : ℕ) : Set ℝ :=
  {x | ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (A : Matrix (Option J) (Option J) ℝ),
     Fintype.card J + 1 = n ∧ A.PosSemidef ∧ (∀ i, 0 < A i i) ∧
     x = realSelected A / A.permanent}

def cReal (n : ℕ) := sSup (realScores n)
def cComplex (n : ℕ) := sSup (complexScores n)

theorem lift_selected (A : Matrix (Option I) (Option I) ℝ) :
    selected (liftA A) = realSelected A := by
  apply sum_congr rfl
  intro i _
  change ‖(A none (some i) : ℂ)‖^2 * (liftA (omitTwo A i)).permanent.re = _
  rw [per_lift,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem real_sub (n : ℕ) : realScores n ⊆ complexScores n := by
  rintro x ⟨J,f,d,A,h,p,q,rfl⟩
  exact ⟨J,f,d,liftA A,h,lift_psd p,fun i => q i,
    by rw [lift_selected,per_lift,Complex.ofReal_re]⟩

variable {D : Type} [Fintype D] [DecidableEq D]

theorem wick_selected (W : Option I → D → ℂ) :
    selected (gram W) = ∫ z, topPart (W none) (W ∘ some) z ∂cloud D := by
  unfold selected topPart
  rw [integral_finsetSum _ (fun i _ =>
    (moments_sq (dropRow (W ∘ some) i)).int.const_mul _)]
  apply sum_congr rfl
  intro i _
  rw [integral_const_mul]
  exact congrArg (fun x => ‖slope (W none) (W (some i))‖^2 * x) (wick (dropRow (W ∘ some) i)).symm

theorem wick_base (W : Option I → D → ℂ) :
    (gram W).permanent.re = ∫ z, basePart (W none) (W ∘ some) z ∂cloud D := by
  rw [←wick]
  simp only [Fintype.prod_option,basePart,productSq,Function.comp_apply]

theorem matrix_bound {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hs : 10 * exp (22*k) ≤ rate n k) {x : ℝ} (hx : x ∈ complexScores n) :
    x ≤ rate n k := by
  obtain ⟨J,f,d,A,h,p,q,rfl⟩ := hx
  apply (div_le_iff₀ (per_positive p q)).mpr
  obtain ⟨W,rfl⟩ := factor_psd p
  rw [wick_selected,wick_base]
  exact scaled_cloud _ _ (q none) (by omega) hk hkn hs

end Transposition
