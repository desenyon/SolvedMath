module
public import K.Embed
@[expose] public section
noncomputable section
namespace Slice
open QP Matrix Finset
open scoped ComplexOrder
variable {m : ℕ} {H : Map 6}

theorem row_ok (h : Fits H) (hm : 3 ≤ m) (i j : Fin (m+6)) :
    (∑ a, coeff (complete m H) a a i j) = if i = j then 1 else 0 := by
  have hp : (m:ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  by_cases e : i = j
  · subst j
    rw [ite_eq_left rfl]
    refine Fin.addCases (m:=m) ?_ ?_ i <;> intro b
    · simp only [Fin.sum_univ_add (a:=m) (b:=6),complete_entry,e3,zero_add,ite_true,and_self,
        fill_ll,fill_lr,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←sum_div,deficits]
      field_simp
      ring
    · simp only [Fin.sum_univ_add (a:=m) (b:=6),complete_entry,e1,e5,zero_add,ite_true,and_self,
        fill_rl,fill_rr,add_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [mul_div_cancel₀ _ hp,row]
      ring
  · simp only [complete_entry,e,and_false,ite_false,add_zero]
    revert e
    refine Fin.addCases (m:=m) ?_ ?_ i <;> intro x <;>
      refine Fin.addCases (m:=m) ?_ ?_ j <;> intro y e
    · simp only [e3,sum_const_zero]
    · simp only [e3,sum_const_zero]
    · simp only [e4,sum_const_zero]
    · simp only [Fin.sum_univ_add (a:=m) (b:=6),e1,e5,sum_const_zero,zero_add]
      exact h.rows x y (fun he => e (congrArg _ he))

theorem col_ok (h : Fits H) (hm : 3 ≤ m) (i j : Fin (m+6)) :
    (∑ a, coeff (complete m H) i j a a) = if i = j then 1 else 0 := by
  have hp : (m:ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  by_cases e : i = j
  · subst j
    rw [ite_eq_left rfl]
    refine Fin.addCases (m:=m) ?_ ?_ i <;> intro b
    · simp only [Fin.sum_univ_add (a:=m) (b:=6),complete_entry,e1,zero_add,ite_true,and_self,
        fill_ll,fill_rl,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←sum_div]
      field_simp
      ring
    · simp only [Fin.sum_univ_add (a:=m) (b:=6),complete_entry,e3,e5,zero_add,ite_true,and_self,
        fill_lr,fill_rr,add_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [mul_div_cancel₀ _ hp,Slice.col]
      ring
  · simp only [complete_entry,e,false_and,ite_false,add_zero]
    revert e
    refine Fin.addCases (m:=m) ?_ ?_ i <;> intro x <;>
      refine Fin.addCases (m:=m) ?_ ?_ j <;> intro y e
    · simp only [e1,sum_const_zero]
    · simp only [e1,sum_const_zero]
    · simp only [e2,sum_const_zero]
    · simp only [Fin.sum_univ_add (a:=m) (b:=6),e3,e5,sum_const_zero,zero_add]
      exact h.cols x y (fun he => e (congrArg _ he))

theorem complete_bst (h : Fits H) (hm : 3 ≤ m) : bistochastic (complete m H) :=
  marginal (complete_pos h hm) (row_ok h hm) (col_ok h hm)
end Slice
