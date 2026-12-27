module
public import S.Gram
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FinCases
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section
noncomputable section
namespace Four
open Matrix MvPolynomial Finset Real
open scoped Kronecker

def vec : Fin 4 → Fin 3 → ℝ :=
  ![![1,√2,0],![1,-√2,0],![-1,0,√2],![-1,0,-√2]]

def simplex : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if i=j then 1 else -(1/3)

def ones (k : ℕ) : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun _ _ => 1
def repeated (k : ℕ) (i : Fin 4 × Fin k) := vec i.1

theorem dot (i j : Fin 4) : ∑ d, vec i d * vec j d = 3 * simplex i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ,vec,simplex,mul_neg,neg_mul]

theorem gram_eq (k : ℕ) :
    gram (repeated k) = (3:ℝ) • (simplex ⊗ₖ ones k) := by
  ext i j
  simp [gram,repeated,Matrix.kroneckerMap_apply,ones,dot]

theorem lf_vec (v : Fin 3 → ℝ) :
    lf v = C (v 0) * X 0 + C (v 1) * X 1 + C (v 2) * X 2 := by
  simp [lf,Fin.sum_univ_succ,X,C_mul_monomial,add_assoc]

def quad (j : Fin 3) : MvPolynomial (Fin 3) ℝ := X 0 ^ 2 + C (-2) * X j ^ 2

theorem all_vec : ∏ i, lf (vec i) = quad 1 * quad 2 := by
  have e : (C (√2) : MvPolynomial (Fin 3) ℝ) ^ 2 = 2 := by
    rw [←map_pow,sq_sqrt (by norm_num),map_ofNat]
  simp [Fin.prod_univ_succ,lf_vec,vec,quad]
  ring_nf
  rw [e,show (4:ℕ)=2*2 by decide,pow_mul (C (√2)),e,map_ofNat]
  ring

theorem all_rep (k : ℕ) :
    ∏ i, lf (repeated k i) = quad 1 ^ k * quad 2 ^ k := by
  simp [Fintype.prod_prod_type,repeated,Finset.prod_pow,all_vec,mul_pow]

end Four
