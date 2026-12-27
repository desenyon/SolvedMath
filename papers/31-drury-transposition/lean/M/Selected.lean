module
public import M.Branch
public import M.Total

@[expose] public section
noncomputable section
namespace Remainder
open Finset Equiv Modulus Real Transposition
open scoped ComplexConjugate

theorem const_term {K : Type} [Fintype K] [DecidableEq K] (V : K → D → ℂ)
    (d : D) (h : ∀ i, ‖V i d‖ = 1) :
    ‖project id (word V) (fun _ => d)‖ = fac (Fintype.card K) := by
  let x := fun _ : K => d
  have a : ‖word V x‖ = 1 := by simp [word,norm_prod,x,h]
  change ‖project id (word V) x‖ = _
  have b (σ : Perm K) : x ∘ σ = x := rfl
  simp only [project,id_eq,b,sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul,
    norm_mul,Complex.norm_natCast,a,mul_one,fac]

theorem two_terms {K : Type} [Fintype K] [DecidableEq K] [Nonempty K] (V : K → D → ℂ)
    (h₀ : ∀ i, ‖V i 0‖ = 1) (h₁ : ∀ i, ‖V i 1‖ = 1) :
    2 * fac (Fintype.card K) ≤ (gram V).permanent.re := by
  let x := fun _ : K => (0:D)
  let y := fun _ : K => (1:D)
  obtain ⟨k⟩ := ‹Nonempty K›
  have ne : x ≠ y := fun e => (by decide : (0:D) ≠ 1) (congrFun e k)
  have a : ‖project id (word V) x‖ = _ := const_term V 0 h₀
  have b : ‖project id (word V) y‖ = _ := const_term V 1 h₁
  apply le_of_mul_le_mul_left _ (fac_pos (Fintype.card K))
  rw [gram_sum,←full_sq,size_sq]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ ({x,y} : Finset (K → D)))
    (fun _ _ _ => sq_nonneg _))
  rw [sum_pair ne,a,b]; exact le_of_eq (by ring)

variable [Start] {n l : ℕ}

theorem selected_factor (i : Idx n l) :
    gram (augment (array n l)) none (some i) = (level i : ℂ) := by
  simp [gram_apply,augment,D,Fin.sum_univ_succ,array,row]

theorem two_deleted (h : Scale n l) (i : Idx n l) :
    2 * fac (n-1) ≤ (omitTwo (gram (augment (array n l))) i).permanent.re := by
  have c : Fintype.card {j // j ≠ i} = n-1 := by
    rw [Fintype.card_subtype_compl (fun j => j = i),card_array h]
    simp
  have : Nonempty {j // j ≠ i} := Fintype.card_pos_iff.mp (by
    rw [c]
    have := h.lo
    have : 0 < l^2 := pow_pos h.pos _
    omega)
  rw [←c]
  apply two_terms (dropRow (array n l) i)
  · intro j
    change ‖conj (phase j.val)‖ = 1
    rw [Complex.norm_conj,phase_unit]
  · exact fun j => phase_unit j.val

theorem level_eq (h : Scale n l) : ∑ i : Idx n l, level i ^2 = n * load n l := by
  have np : (0:ℝ) < n := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) h.room
  rw [Fintype.sum_sum_type,Fintype.sum_sigma,load,←sum_coe_sort (Icc first l)]
  simp only [level,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    sum_const_zero,zero_add,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  field_simp

theorem numerator (h : Scale n l) :
    2 * fac n * load n l ≤ selected (gram (augment (array n l))) := by
  have f : fac n = (n:ℝ) * fac (n-1) := by
    have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) h.room
    unfold fac
    exact_mod_cast (show n.factorial = n * (n-1).factorial by
      cases n with
      | zero => omega
      | succ n => rw [Nat.factorial_succ,Nat.add_sub_cancel])
  calc
    _ = (∑ i : Idx n l, level i ^2) * (2 * fac (n-1)) := by rw [level_eq h,f]; ring
    _ ≤ _ := by
      rw [sum_mul,selected]
      apply sum_le_sum
      intro i _
      rw [selected_factor,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      exact mul_le_mul_of_nonneg_left (two_deleted h i) (sq_nonneg _)

end Remainder
