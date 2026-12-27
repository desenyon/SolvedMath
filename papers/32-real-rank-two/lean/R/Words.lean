module
public import R.Binary
public import R.Fibers
@[expose] public section
noncomputable section
namespace Plane
open Finset Equiv Polynomial Matrix
variable {I : Type} (a b : I → ℝ)
def gram2 := Matrix.of fun i j => a i*a j+b i*b j
def slot (i : I) (c : Bool) := if c then a i else b i
def power (c : Bool) : ℕ := if c then 1 else 0

variable [Fintype I]
def word (x : I → Bool) := ∏ i, slot a b i (x i)
def tally (x : I → Bool) := ∑ i, power (x i)

theorem tally_eq (x : I → Bool) : tally x = Fintype.card {i // x i = true} := by
  rw [Fintype.card_subtype,card_filter]; rfl

theorem tally_le (x : I → Bool) : tally x ≤ Fintype.card I := by
  rw [tally_eq,Fintype.card_subtype]
  exact card_filter_le _ _

theorem tally_false (x : I → Bool) :
    Fintype.card {i // x i = false} = Fintype.card I-tally x := by
  rw [tally_eq]
  simpa using Fintype.card_subtype_compl (fun i => x i = true)

omit [Fintype I] in
theorem lin_sum (i : I) :
    lin (a i) (b i) = ∑ c, C (slot a b i c)*X^power c := by
  simp [lin,slot,power,add_comm]

variable [DecidableEq I]
theorem expand_word :
    prodLin a b univ = ∑ x : I → Bool, C (word a b x)*X^tally x := by
  simp_rw [prodLin,lin_sum]
  rw [Fintype.prod_sum (κ:=fun _ => Bool)]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib,word,tally,map_prod,Finset.prod_pow_eq_pow_sum]

theorem coeff_word (k : ℕ) :
    seqP a b univ k = ∑ x : I → Bool, if tally x = k then word a b x else 0 := by
  rw [seqP,expand_word,finsetSum_coeff]
  exact sum_congr rfl fun x _ => by simp [eq_comm]


theorem gram_word :
    (gram2 a b).permanent =
    ∑ x : I → Bool, word a b x * ∑ σ : Perm I, word a b (x ∘ σ) := by
  have h (i j : I) : gram2 a b i j = ∑ c, slot a b i c*slot a b j c := by
    simp [gram2,slot]
  simp only [permanent,h,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [Fintype.prod_sum (κ:=fun _ => Bool)]
  symm
  apply Fintype.sum_equiv (arrowCongr σ.symm (Equiv.refl Bool))
  intro x
  change word a b x * word a b (x ∘ σ) =
    ∏ i, slot a b (σ i) (x (σ i))*slot a b i (x (σ i))
  rw [prod_mul_distrib,Equiv.prod_comp σ (fun i => slot a b i (x i))]
  rfl

theorem number (x y : I → Bool) :
    (Fintype.card {σ : Perm I // y = x ∘ σ} : ℝ) =
      if tally x = tally y then fac (Fintype.card I-tally x)*fac (tally x) else 0 := by
  rw [match_card,Fintype.prod_bool,tally_false,tally_false,←tally_eq,←tally_eq]
  by_cases h : tally x = tally y
  · simp [h,fac,mul_comm]
  · simp [h,Ne.symm h]

def weight (m k : ℕ) := fac (m-k)*fac k

theorem row_word (x : I → Bool) :
    ∑ σ : Perm I, word a b (x ∘ σ) =
      weight (Fintype.card I) (tally x)*seqP a b univ (tally x) := by
  rw [←sum_matches x (word a b),coeff_word,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : tally x = tally y
  · simp [number,weight,h]
  · simp [number,h,Ne.symm h]

theorem permanent_coeff {n : ℕ} (hn : Fintype.card I < n) :
    (gram2 a b).permanent =
      ∑ k ∈ range n, weight (Fintype.card I) k * seqP a b univ k^2 := by
  rw [gram_word]
  simp only [row_word]
  trans ∑ k ∈ range n, ∑ x : I → Bool, if k=tally x then
      word a b x * (weight (Fintype.card I) k * seqP a b univ k) else 0
  · rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_ite_eq',ite_eq_left (mem_range.mpr ((tally_le x).trans_lt hn))]
  refine sum_congr rfl fun k _ => ?_
  rw [show weight (Fintype.card I) k * seqP a b univ k^2 =
      seqP a b univ k * (weight (Fintype.card I) k*seqP a b univ k) by ring]
  conv_rhs => lhs; rw [coeff_word]
  rw [sum_mul]
  exact sum_congr rfl fun x _ => by simp [ite_mul,eq_comm]
end Plane
