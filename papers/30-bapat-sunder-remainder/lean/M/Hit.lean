module
public import M.Weighted

@[expose] public section
noncomputable section
namespace Remainder
open Finset Equiv Modulus Sum Matrix
open scoped ComplexConjugate
variable {K I J B : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype B]

theorem quad_sub (A : Matrix K K ℂ) (t : K → ℂ) (e : I ≃ K) :
    quad (A.submatrix e e) (t ∘ e) = quad A t := by
  apply Fintype.sum_equiv (permCongr e)
  intro σ
  apply congrArg₂ (· * ·)
  · apply Fintype.prod_equiv e
    intro i
    simp [permCongr_apply]
  · apply Fintype.sum_equiv e
    intro i
    simp [permCongr_apply]

def crossCost (σ : Perm (I ⊕ J)) : ℝ :=
  ∑ i : I, if (σ (inl i)).isLeft then 0 else 1

def leftVec (x : I ⊕ J) : ℂ := if x.isLeft then 1 else 0

omit [DecidableEq I] [DecidableEq J] [Fintype J] in
theorem cross_cost (σ : Perm (I ⊕ J)) (γ : Perm I × Perm J) :
    crossCost (blocks γ * σ) = crossCost σ ∧ crossCost (σ * blocks γ) = crossCost σ := by
  constructor
  · simp only [crossCost,Perm.mul_apply,blocks,sumCongr_apply,isLeft_map]
  · exact Equiv.sum_comp γ.1 (fun i => if (σ (inl i)).isLeft then (0:ℝ) else 1)

omit [DecidableEq I] [DecidableEq J] in
theorem cross_wt (σ : Perm (I ⊕ J)) :
    (crossCost σ:ℂ) = Fintype.card I - weight leftVec σ := by
  rw [eq_sub_iff_add_eq,weight,Fintype.sum_sum_type]
  simp only [crossCost,Complex.ofReal_sum,leftVec,isLeft_inl,isLeft_inr,↓reduceIte,
    Bool.false_eq_true,mul_one,mul_zero,sum_const_zero,add_zero]
  rw [←sum_add_distrib]
  have a (b : Bool) : ↑(if b then (0:ℝ) else 1) + conj (if b then (1:ℂ) else 0) = 1 := by
    cases b <;> simp
  simp only [a,sum_const,card_univ,nsmul_eq_mul,mul_one]

theorem projected_pos [Nonempty B] (V : I ⊕ J → B → ℂ) (σ : Perm (I ⊕ J)) :
    0 ≤ (∑ x, conj (project blocks (word V) x) * project blocks (word V) (x ∘ σ)).re := by
  rw [split_word]
  let F := word (V ∘ inl)
  let G := word (V ∘ inr)
  obtain ⟨τ,γ,h,he⟩ := block_factor σ
  have e (x : I ⊕ J → B) : project blocks (separate F G) (x ∘ σ) =
      project blocks (separate F G) (x ∘ τ) := by
    have eq : x ∘ σ = (x ∘ τ) ∘ blocks γ := funext fun i => congrArg x (he i)
    rw [eq,block_inv]
  change 0 ≤ (∑ x, conj (project blocks (separate F G) x) *
    project blocks (separate F G) (x ∘ σ)).re
  simp only [e]
  rw [factor_project]
  exact cross_pos _ _ h

theorem left_bound [Nonempty B] (V : I ⊕ J → B → ℂ) :
    (quad (gram V) leftVec).re ≤ (Fintype.card I:ℝ) * (gram V).permanent.re := by
  have u := weighted_pos V crossCost blocks
    (fun t σ => (cross_cost σ t).1) (fun t σ => (cross_cost σ t).2)
    (fun _ => sum_nonneg fun _ _ => by split <;> norm_num) (projected_pos V)
  simp only [cross_wt,sub_mul,sum_sub_distrib,←mul_sum,mul_comm (weight _ _) (term _ _)] at u
  change 0 ≤ ((Fintype.card I:ℂ) * (gram V).permanent - quad (gram V) leftVec).re at u
  rw [Complex.sub_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at u
  exact sub_nonneg.mp u

def ind (S : Finset K) (i : K) : ℂ := if i ∈ S then 1 else 0

theorem ind_bound [Nonempty B] (V : K → B → ℂ) (S : Finset K) :
    (quad (gram V) (ind S)).re ≤ (S.card:ℝ) * (gram V).permanent.re := by
  let e := sumCompl (fun i : K => i ∈ S)
  have a : leftVec = ind S ∘ e := by
    funext i
    rcases i with i|i
    · exact (ite_eq_left i.property).symm
    · exact (ite_eq_right i.property).symm
  have u := left_bound (V ∘ e)
  rw [gram_relabel V e,a] at u
  have eq : gram (V ∘ e) = (gram V).submatrix e e := rfl
  rw [eq,quad_sub,Fintype.card_coe] at u
  exact u

end Remainder
