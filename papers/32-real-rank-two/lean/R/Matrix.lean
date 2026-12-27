module
public import R.Rank
public import R.Gamma
@[expose] public section
noncomputable section
namespace Plane
open Matrix Finset Polynomial

variable {I : Type}
def omitTwo (A : Matrix (Option I) (Option I) ℝ) (i : I) :=
  A.submatrix (fun j : {j // j ≠ i} => some j.val) (fun j : {j // j ≠ i} => some j.val)

variable [Fintype I] [DecidableEq I]

def selected (A : Matrix (Option I) (Option I) ℝ) : ℝ :=
  ∑ i, A none (some i)^2 * (omitTwo A i).permanent

theorem per_pos (x y : I → ℝ) (hp : ∀ i, 0 < gram2 x y i i) :
    0 < (gram2 x y).permanent := by
  have h : prodLin x y univ ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i _
    by_contra hn
    have e := congrArg (fun p : ℝ[X] => p.coeff 0) hn
    have f := congrArg (fun p : ℝ[X] => p.coeff 1) hn
    simp [lin] at e f
    simpa [gram2,e,f] using hp i
  obtain ⟨k,hk⟩ : ∃ k, seqP x y univ k ≠ 0 := by
    by_contra! hn
    apply h
    ext k
    rw [coeff_zero]; exact hn k
  rw [permanent_coeff _ _ (Nat.lt_succ_self _)]
  have pos (j : ℕ) : 0 < weight (Fintype.card I) j := mul_pos (fp _) (fp _)
  apply sum_pos' (fun i _ => mul_nonneg (pos _).le (sq_nonneg _))
  refine ⟨k,mem_range.mpr ?_,mul_pos (pos _) (sq_pos_of_ne_zero hk)⟩
  by_contra! hm
  exact hk (seq_vanish _ _ _ _ (by rw [card_univ]; omega))

variable (a b : Option I → ℝ) {n : ℕ}

theorem full_per (hb : b none = 0) (hn : Fintype.card I < n) :
    (gram2 a b).permanent = a none^2 * ∑ k ∈ range n,
      fac ((univ : Finset I).card-k) * denLine (a ∘ some) (b ∘ some) (univ : Finset I) k := by
  rw [permanent_coeff _ _ (show Fintype.card (Option I) < n+1 by rw [Fintype.card_option]; omega),
    sum_range_succ']
  have h : prodLin a b univ = lin (a none) (b none) *
      prodLin (a ∘ some) (b ∘ some) univ := by
    rw [prodLin,Fintype.prod_option]; rfl
  simp only [seqP,h,lin_zero,hb,zero_mul,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [lin_succ,zero_mul,zero_add,weight,Fintype.card_option,Nat.add_sub_add_right,
    card_univ,denLine,seqP]
  ring

theorem card_missing (i : I) :
    Fintype.card {j // j ≠ i} = Fintype.card I - 1 := by
  simp

theorem erased_per (i : I) (hn : Fintype.card I < n) :
    (omitTwo (gram2 a b) i).permanent =
      ∑ k ∈ range (n-1), fac (Fintype.card I-(k+1))*fac k *
        seqP (a ∘ some) (b ∘ some) (univ.erase i) k ^ 2 := by
  let A := fun j : {j // j ≠ i} => a (some j.val)
  let B := fun j : {j // j ≠ i} => b (some j.val)
  change (gram2 A B).permanent = _
  have f : prodLin (a ∘ some) (b ∘ some) (univ.erase i) = prodLin A B univ :=
    prod_subtype (p:=fun j => j ≠ i) _ (by simp) _
  have hp : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [permanent_coeff _ _ (show Fintype.card {j // j ≠ i} < n-1 by rw [card_missing]; omega)]
  refine sum_congr rfl fun k _ => ?_
  rw [weight,card_missing,show Fintype.card I-1-k=Fintype.card I-(k+1) by omega,
    seqP,seqP,f]

theorem selected_per (hb : b none = 0) (hn : Fintype.card I < n) :
    selected (gram2 a b) = a none^2 * ∑ k ∈ range n,
      fac ((univ : Finset I).card-k)*numLine (a ∘ some) (b ∘ some) univ k := by
  have h : n-1+1=n := by omega
  conv_rhs => rhs; arg 1; rw [←h]
  rw [sum_range_succ',numLine,ite_eq_left rfl,mul_zero,add_zero]
  simp only [numLine,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,deleted,mul_sum,card_univ]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [erased_per a b i hn,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [gram2,of_apply,hb,zero_mul,add_zero,Function.comp_apply]
  ring
theorem matrix_bound {A : Matrix (Option I) (Option I) ℝ} (ha : A.PosSemidef)
    (hp : ∀ i, 0 < A i i) (hr : A.rank ≤ 2) :
    0 < A.permanent ∧ selected A / A.permanent ≤ sharp := by
  obtain ⟨x,y,rfl,hb⟩ := rank_factor ha hr none (hp none)
  have pd := per_pos x y hp
  refine ⟨pd,(div_le_iff₀ pd).mpr ?_⟩
  let n := Fintype.card I + 40
  have hn : 40 ≤ n := by unfold n; omega
  have hl : Fintype.card I < 2*n := by unfold n; omega
  rw [selected_per _ _ hb hl,full_per _ _ hb hl,mul_left_comm sharp]
  exact mul_le_mul_of_nonneg_left
    (two_var _ _ _ hn (by rw [card_univ]; exact hl)) (sq_nonneg _)
end Plane
