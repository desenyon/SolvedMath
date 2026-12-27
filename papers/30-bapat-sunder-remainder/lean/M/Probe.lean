module
public import M.Branch
public import M.Extract

@[expose] public section
noncomputable section
namespace Remainder
open Finset Equiv Modulus Sum
open scoped ComplexConjugate

variable {n l : ℕ}

def probe (n l : ℕ) (i : Idx n l) := conj (phase i) * level i / (n:ℂ)

theorem probe_norm (n l : ℕ) (i : Idx n l) :
    ‖probe n l i‖^2 = level i ^ 2 / (n:ℝ)^2 := by
  rw [probe,norm_div,norm_mul,Complex.norm_conj,phase_unit,one_mul,Complex.norm_real,
    Complex.norm_natCast,Real.norm_eq_abs,div_pow,sq_abs]

theorem probe_load (h : Scale n l) :
    (n:ℝ) * size (probe n l)^2 = load n l := by
  have np : (0:ℝ) < n := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) h.room
  rw [size_sq,Fintype.sum_sum_type,Fintype.sum_sigma,load,←sum_coe_sort (Icc 1 l)]
  simp only [probe_norm,level,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,
    sum_const_zero,zero_add,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  field_simp

theorem pick_row (x : State n l) (i : Idx n l) (hi : x i = 0) :
    probe n l i * word (array n l) (pick i x) =
      ((level i ^2 / n : ℝ):ℂ) * word (array n l) x := by
  unfold word
  rw [←mul_prod_erase _ _ (mem_univ i),←mul_prod_erase _ (fun j => array n l j (x j)) (mem_univ i)]
  have e : ∏ j ∈ univ.erase i, array n l j (pick i x j) =
      ∏ j ∈ univ.erase i, array n l j (x j) := by
    apply prod_congr rfl
    intro j hj
    rw [pick_apply,ite_eq_right (mem_erase.mp hj).1]
  rw [e,←mul_assoc,←mul_assoc,pick_apply,ite_eq_left rfl,hi,swap_apply_left]
  congr 1
  simp [array,row,probe]
  ring

theorem count_weight {s : ℕ} (y : Fin s → D) (a : ℝ) :
    (∑ j, if y j = 0 then a else 0) =
      (s:ℝ)*a - ((count y 1+count y 2:ℕ):ℝ)*a := by
  rw [sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul,
    ←Fintype.card_subtype,←count_card]
  have e : (count y 0:ℝ) + ((count y 1+count y 2:ℕ):ℝ) = s := by
    exact_mod_cast (show count y 0+(count y 1 + count y 2) = s by
      rw [←add_assoc,count_fin])
  linarith only [congrArg (· * a) e]

theorem saved (x : State n l) :
    ∑ i, (if x i = 0 then level i ^2 / (n:ℝ) else 0) = load n l - loss x := by
  rw [Fintype.sum_sum_type,Fintype.sum_sigma,load,←sum_coe_sort (Icc 1 l),loss,←sum_sub_distrib]
  have a (i : Fin (n-tri l)) :
      (if x (inl i) = 0 then level (n:=n) (l:=l) (inl i) ^2 / (n:ℝ) else 0) = 0 := by
    simp [level]
  rw [sum_congr rfl (fun i _ => a i),sum_const_zero,zero_add]
  refine sum_congr rfl fun s _ => ?_
  convert count_weight (layer x s) (height n l s.val ^ 2 / (n:ℝ)) using 1
  · rfl
  ring

theorem pick_exact (x : State n l) :
    picked (array n l) (probe n l) x =
      (load n l : ℂ) * word (array n l) x - missed x := by
  rw [missed,←sub_mul,←Complex.ofReal_sub,←saved,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  split
  next hi => exact pick_row x i hi
  simp

theorem take_branch (h : Scale n l) :
    load n l * size (branch n l 0) ≤ size (project id (picked (array n l) (probe n l))) +
      size (project id (errorPart (n:=n) (l:=l))) := by
  let U := project id (picked (array n l) (probe n l))
  let E := project id (errorPart (n:=n) (l:=l))
  have e : size ((load n l:ℂ) • branch n l 0) ≤ size (U+E) := by
    apply square_root_le (size_nn _)
    rw [size_sq,size_sq]
    refine sum_le_sum fun y _ => ?_
    rw [Pi.smul_apply,smul_eq_mul,branch,Pi.add_apply]
    split
    next g =>
      unfold E U
      rw [←error_support h y g]
      simp only [allW,project,pick_exact,sum_sub_distrib,←mul_sum,sub_add_cancel]
      exact le_rfl
    simp
  rw [size_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (show 0 ≤ load n l by rw [←probe_load h]; positivity)] at e
  exact e.trans (size_add U E)

end Remainder
