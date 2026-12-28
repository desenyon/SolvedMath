module
public import N.Frame

@[expose] public section
noncomputable section
namespace Binary
open Finset
open scoped Classical

def copies (n r k : ℕ) := 2^r / (n+1-k) + 1

abbrev Family (n r : ℕ) := Σ C : Finset (Fin n), Fin (copies n r C.card)

theorem word_count (r : ℕ) : Fintype.card (Space r) = 2^r := by
  rw [← Nat.card_eq_fintype_card,binary_card,dimension]

theorem room {n : ℕ} (r : ℕ) (H : Finset (Fin n)) (p : H ≠ univ) :
    Nonempty (Space r ↪ (↥Hᶜ × Fin (copies n r (H.card+1)))) := by
  apply Function.Embedding.nonempty_of_card_le
  have u : H.card < n := by simpa using card_lt_card (ssubset_univ_iff.mpr p)
  rw [word_count,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,card_compl,Fintype.card_fin,
    copies,show n+1-(H.card+1) = n-H.card by omega]
  exact (Nat.lt_mul_div_succ _ (by omega : 0 < n-H.card)).le

theorem slot_count (n r : ℕ) :
    (n+1)*Fintype.card (Family n r) ≤ (n+1)*2^n + 2^r*2^(n+1) := by
  have f := sum_powerset_apply_card (x:=univ (α:=Fin n)) (copies n r)
  rw [powerset_univ,card_univ,Fintype.card_fin] at f
  simp only [smul_eq_mul] at f
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [f,mul_sum]
  calc
    _ ≤ ∑ i ∈ range (n+1), ((n+1)*n.choose i + 2^r*(n+1).choose i) := by
      apply sum_le_sum
      intro i _
      unfold copies
      rw [mul_add,mul_one,mul_add,add_comm]
      apply Nat.add_le_add_left
      rw [← mul_assoc,mul_comm (n+1),Nat.choose_mul_succ_eq,mul_assoc,mul_comm (2^r)]
      exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum,Nat.sum_range_choose]
      apply Nat.add_le_add_left
      apply Nat.mul_le_mul_left
      rw [← Nat.sum_range_choose (n+1)]
      exact sum_le_sum_of_subset (range_mono (Nat.le_succ _))
