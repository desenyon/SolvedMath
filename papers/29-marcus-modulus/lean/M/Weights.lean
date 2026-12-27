module
public import M.Minor
public import M.Rows

@[expose] public section
noncomputable section
namespace Modulus
open Equiv Finset Matrix Sum
variable {I : Type}

structure Cor (C : Matrix I I ℝ) : Prop where
  diag : ∀ i, C i i = 1
  nn : ∀ i j, 0 ≤ C i j
  sym : ∀ i j, C i j = C j i
  le : ∀ i j, C i j ≤ 1

namespace Cor
variable {C : Matrix I I ℝ} (h : Cor C)
variable [Fintype I] [DecidableEq I]

theorem total : ∑ σ : Perm I, ∏ i, C i (σ i) = C.permanent := permanent_transpose C

include h in
theorem one_le : 1 ≤ C.permanent := by
  rw [←total]
  have ht := single_le_sum (s:=univ) (f:=fun σ : Perm I => ∏ i, C i (σ i))
    (fun _ _ => prod_nonneg fun _ _ => h.nn _ _) (mem_univ (1:Perm I))
  simpa [h.diag] using ht

include h in
theorem pos : 0 < C.permanent := lt_of_lt_of_le zero_lt_one h.one_le

end Cor

namespace Cor
variable {C : Matrix I I ℝ} [Fintype I] [LinearOrder I] (h : Cor C)

def law : Law I where
  w σ := (∏ i, C i (σ i))/C.permanent
  nn σ := div_nonneg (prod_nonneg fun _ _ => h.nn _ _) h.pos.le
  total := by rw [←sum_div,total,div_self h.pos.ne']

theorem law_sym (i j : I) : h.law.p i j = h.law.p j i := by
  apply Fintype.sum_equiv (Equiv.inv (Perm I))
  intro σ
  have he : h.law.w σ = h.law.w σ⁻¹ := by
    change (∏ i, C i (σ i))/_ = (∏ i, C i (σ⁻¹ i))/_
    rw [←Equiv.prod_comp σ (fun i => C i (σ⁻¹ i))]
    congr 1
    apply prod_congr rfl
    intro k _
    simp only [Perm.inv_def,symm_apply_apply]
    exact h.sym _ _
  change h.law.w σ * (if σ i = j then 1 else 0) =
    h.law.w σ⁻¹ * (if σ⁻¹ j = i then 1 else 0)
  simp only [he,Perm.inv_eq_iff_eq,eq_comm (a:=j)]

theorem law_fixed (i : I) : 0 < h.law.p i i := by
  have hp : 0 < h.law.w 1 := by
    change 0 < (∏ k, C k ((1 : Perm I) k))/C.permanent
    simpa [h.diag] using (one_div_pos.mpr h.pos)
  exact h.law.p_pos _ hp i

theorem law_move {i j : I} (ne : i ≠ j) (hc : 0 < C i j) : 0 < h.law.moved i := by
  have hp : 0 < h.law.w (swap i j) := by
    apply div_pos _ h.pos
    apply prod_pos
    intro k _
    by_cases a : k = i
    · rw [a,swap_apply_left]; exact hc
    by_cases b : k = j
    · rw [b,swap_apply_right,h.sym]; exact hc
    rw [swap_apply_of_ne_of_ne a b,h.diag]; norm_num
  have he := h.law.p_pos _ hp i
  rw [swap_apply_left] at he
  exact he.trans_le (h.law.p_le ne)

variable {J : Type} [Fintype J] [DecidableEq J]

theorem law_pair (e : Bool ⊕ J ≃ I) (τ : Perm Bool) :
    h.law.pair (e (inl false)) (e (inl true)) (e (inl (τ false))) (e (inl (τ true))) =
    (∏ i, C (e (inl i)) (e (inl (τ i)))) *
      (C.submatrix (e ∘ inr) (e ∘ inr)).permanent / C.permanent := by
  rw [←mass_minor,Finset.sum_div]
  apply sum_congr rfl
  intro σ _
  simp [law,Bool.forall_bool,mul_ite,ite_div]

def scaled (v : I → ℝ) (i j : I) := C i j*v j/v i

theorem scaled_law {v : I → ℝ} (hv : ∀ i, 0 < v i) :
    h.law.Weighted (scaled (C:=C) v) C.permanent := by
  refine ⟨fun i j => div_nonneg (mul_nonneg (h.nn i j) (hv j).le) (hv i).le,?_,h.pos,?_⟩
  · intro i
    rw [scaled,h.diag,one_mul,div_self (hv i).ne']
  · intro σ
    simp only [scaled,prod_div_distrib,prod_mul_distrib,Equiv.prod_comp σ v,
      mul_div_cancel_right₀ _ (prod_pos (fun i _ => hv i)).ne']
    rfl

end Cor
end Modulus
