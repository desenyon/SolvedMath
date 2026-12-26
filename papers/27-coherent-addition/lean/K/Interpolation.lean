module
public import QP.Gamma
public import Mathlib.Algebra.Polynomial.Roots
@[expose] public section
noncomputable section
namespace Shift
open QP Finset Polynomial

def family (A B : Tensor ℂ 4) (z : ℂ) : Tensor ℂ 4 :=
  fun a b i j => A a b i j + z * B a b i j

def wedge (A B : Tensor ℂ 4) : ℂ[X] :=
  ∑ σ : P 4, ∑ ρ : P 4, ∑ τ : P 4,
    C (sgn σ * sgn ρ * sgn τ) *
      ∏ a, (C (A a (σ a) (ρ a) (τ a)) + X * C (B a (σ a) (ρ a) (τ a)))

theorem wedge_eval (A B : Tensor ℂ 4) (x : ℂ) :
    eval x (wedge A B) = gamma (family A B x) := by
  simp [gamma,family,wedge,eval_finsetSum,eval_prod]
  simp only [mul_comm x]

theorem wedge_four (A B : Tensor ℂ 4) : (wedge A B).natDegree ≤ 4 := by
  unfold wedge
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => natDegree_sum_le_of_forall_le _ _ fun ρ _ =>
    natDegree_sum_le_of_forall_le _ _ fun τ _ => natDegree_mul_le.trans ?_
  rw [natDegree_C,zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 4, (1:ℕ) := by
      refine sum_le_sum fun a _ => natDegree_add_le_of_degree_le ?_ ?_
      · simp
      · exact natDegree_mul_le.trans (by simp)
    _ = _ := by simp

theorem five (A B : Tensor ℂ 4) (a b c : ℂ)
    (h : ∀ i : Fin 5, gamma (family A B i.val) = a + b * i.val + c * (i.val : ℂ)^2)
    (x : ℂ) : gamma (family A B x) = a + b*x + c*x^2 := by
  let q : ℂ[X] := C a + C b * X + C c * X^2
  have eq (y : ℂ) : eval y q = a + b*y + c*y^2 := by simp [q]
  have bound : q.natDegree ≤ 4 := by
    unfold q
    refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_
    · simp
    · exact natDegree_mul_le.trans (by simp)
    · exact natDegree_mul_le.trans (by simp)
  have hw : wedge A B = q := by
    refine eq_of_natDegree_lt_card_of_eval_eq _ _ (f:=fun i : Fin 5 => (i.val:ℂ)) ?_ ?_ ?_
    · intro i j hij
      change (i.val:ℂ) = j.val at hij
      exact Fin.ext (by exact_mod_cast hij)
    · intro i
      rw [wedge_eval,eq,h]
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le (max_le (wedge_four A B) bound)
  rw [←wedge_eval,hw,eq]
end Shift
