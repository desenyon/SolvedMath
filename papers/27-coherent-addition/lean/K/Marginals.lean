module
public import K.Weights
@[expose] public section
noncomputable section
namespace Shift
open QP Slice Matrix Finset
open scoped ComplexOrder
variable {s : ℝ}

theorem support : ∀ a i j : J,
    (az a a i j = if i=j ∧ i≠a then 1 else 0) ∧
    az i j a a = az a a i j ∧
    (cz a a i j = if i=j ∧ i=a then mark i else 0) ∧
    cz i j a a = cz a a i j := by decide +kernel

theorem start (s : ℂ) (a b i j : J) :
    coeff (raw s 0) a b i j = (az a b i j:ℂ) + s * cz a b i j := by
  rw [raw,op_zero,corner]
  change coeff (base 0) a b i j + s * coeff (sand Q) a b i j = _
  rw [base_entry,Q_entry,zero_mul,add_zero]

theorem row_start (hs : 0 < s) (i j : J) :
    ∑ a, coeff (extMap s 0) a a i j = if i=j then 1 else 0 := by
  by_cases e : i=j
  · subst j
    have hc (a : J) : star (pre s 0 a) * pre s 0 a = (coord s a : ℂ) := by
      rw [mul_comm]; exact sq hs a
    simp only [scaled_entry,hc,sq hs,start,(support _ _ _).1,(support _ _ _).2.2.1,
      ite_true, true_and]
    have hu : (u s:ℂ) * ((1+s)*(u s:ℂ) + 2*(v s:ℂ)) = 1 := by exact_mod_cast (equations hs).1
    have hv : (v s:ℂ) * ((v s:ℂ)+2*(u s:ℂ)) = 1 := by exact_mod_cast (equations hs).2
    fin_cases i <;> norm_num [Fin.sum_univ_succ,coord,mark] <;>
      first | linear_combination hu | linear_combination hv
  · simp [scaled_entry,start,(support _ _ _).1,(support _ _ _).2.2.1,e]

theorem diagonal_symm (a i j : J) (s : ℝ) :
    coeff (extMap s 0) i j a a = coeff (extMap s 0) a a i j := by
  simp only [scaled_entry,start,(support a i j).2.1,(support a i j).2.2.2,pre]
  simp [weight]
  ring_nf; simp

theorem head_sum {m : ℕ} (f : Fin (4+(m+1)) → ℂ) :
    ∑ a, f a = f 0 + ∑ a : Fin (4+m), f a.succ := Fin.sum_univ_succ (n:=4+m) f

theorem row (hs : 0 < s) (m : ℕ) (i j : Fin (4+m)) :
    (∑ a, coeff (extMap s m) a a i j) = if i=j then 1 else 0 := by
  induction m with
  | zero => exact row_start hs i j
  | succ m ih =>
    refine Fin.cases ?_ (fun u => ?_) i <;> refine Fin.cases ?_ (fun v => ?_) j
    · simp [diag_input hs]
    · rw [head_sum,diag_head hs]
      simp [scaled_entry,raw_entry,corner,Ne.symm (Fin.succ_ne_zero v),eq_comm]
    · rw [head_sum,diag_head hs]
      simp [scaled_entry,raw_entry,corner,eq_comm]
    · rw [head_sum,diag_head hs]
      simp only [Fin.succ_ne_zero,false_and,ite_false,zero_add,tail_entry,ih,Fin.succ_inj]

theorem col (hs : 0 < s) (m : ℕ) (i j : Fin (4+m)) :
    (∑ a, coeff (extMap s m) i j a a) = if i=j then 1 else 0 := by
  induction m with
  | zero =>
    exact (sum_congr rfl fun a _ => diagonal_symm a i j s).trans (row_start hs i j)
  | succ m ih =>
    refine Fin.cases ?_ (fun u => ?_) i <;> refine Fin.cases ?_ (fun v => ?_) j
    · simp [diag_head hs]
    · rw [head_sum,diag_input hs]
      simp [scaled_entry,raw_entry,corner,Ne.symm (Fin.succ_ne_zero v)]
    · rw [head_sum,diag_input hs]
      simp [scaled_entry,raw_entry,corner]
    · rw [head_sum,diag_input hs]
      simp only [Fin.succ_ne_zero,false_and,ite_false,zero_add,tail_entry,ih,Fin.succ_inj]

theorem normalized (hs : 0 < s) (m : ℕ) : bistochastic (extMap s m) := by
  have : Nonempty (Fin (4+m)) := ⟨⟨0,by omega⟩⟩
  exact marginal (pos_comp (raw_pos hs.le m) _ _) (row hs m) (col hs m)
end Shift
