module
public import M.Single

@[expose] public section
noncomputable section
namespace Bases
open Finset Modulus Sum Equiv
variable {D J : Type} [Fintype D] [Nonempty D] [DecidableEq J] [Fintype J]
  {x y z : D → ℂ}

theorem cuts_compare (h : Middle x y z) (hx : normalized x) (hy : normalized y)
    (lo : 99/100 ≤ overlap x y) (W : J → D → ℂ) :
    2 * (1+overlap x y ^ 2) * cutSum (separate (word (one z)) (word W)) ≤
      cutSum (separate (word (two x y)) (word W)) := by
  rw [cutSum,cutSum,Fintype.sum_option,Fintype.sum_option,part_none,part_none,one_perm h.unit,
    two_perm hx hy,mul_add]
  apply add_le_add
  · simp only [Fintype.card_prod,Fintype.card_perm,Fintype.card_unit,Fintype.card_bool,
      Nat.factorial_one,one_mul,Nat.cast_mul]
    norm_num [Nat.factorial]
    exact le_of_eq (by ring)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_unique]
  rw [show (default : Unit) = () from rfl,Fintype.sum_bool,←sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro j _
  change 2*(1+overlap x y ^ 2)*term z (word W) j ≤ _
  linarith only [swap_bound h lo (cap hx hy) false j (word W),swap_bound h lo (cap hx hy) true j (word W)]

omit [Nonempty D] in
theorem join_word {I : Type} [Fintype I] [DecidableEq I] (V : I → D → ℂ)
    (W : J → D → ℂ) :
    (gram (Sum.elim V W)).permanent = symmSum (separate (word V) (word W)) := by
  rw [gram_sum,split_word]
  rfl

theorem merge (h : Middle x y z) (hx : normalized x) (hy : normalized y)
    (lo : 99/100 ≤ overlap x y) (W : J → D → ℂ) :
    (1+overlap x y ^ 2) * (gram (Sum.elim (one z) W)).permanent.re ≤
      (gram (Sum.elim (two x y) W)).permanent.re := by
  have he := (cuts_compare h hx hy lo W).trans (first_cuts _ _)
  rw [single_cuts,←join_word,←join_word] at he
  simp only [Fintype.card_prod,Fintype.card_perm,Fintype.card_unit,Fintype.card_bool,
    Nat.factorial_one,one_mul,Nat.cast_mul] at he
  have h2 : (2:ℕ).factorial = 2 := rfl
  rw [h2,Nat.cast_ofNat] at he
  have hp : 0 < ((Fintype.card J).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  apply le_of_mul_le_mul_left _ (show 0 < 2 * ((Fintype.card J).factorial:ℝ) by positivity)
  linarith only [he]

end Bases
