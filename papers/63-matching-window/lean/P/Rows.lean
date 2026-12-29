module
public import P.Lift

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real
open scoped Classical
variable {I F : Type} [Fintype I] [DecidableEq I] {n m : ℕ}

omit [Fintype I] in
theorem perturb (s : Finset I) (x y : I → ℝ) (lo : ∀ i, 0 ≤ x i)
    (le : ∀ i, x i ≤ y i) (hi : ∀ i, y i ≤ 1) :
    (∏ i ∈ s, y i) - ∏ i ∈ s, x i ≤ ∑ i ∈ s, (y i-x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s g h =>
    rw [prod_insert g,prod_insert g,sum_insert g]
    have a := prod_le_one₀ (s:=s) (f:=y) (fun j _ => (lo j).trans (le j)) (fun j _ => hi j)
    have b := prod_le_prod₀ (s:=s) (f:=x) (g:=y) (fun j _ => lo j) (fun j _ => le j)
    linarith only [h,mul_le_mul_of_nonneg_left a (sub_nonneg.mpr (le i)),
      mul_le_of_le_one_left (sub_nonneg.mpr b) ((le i).trans (hi i))]

omit [Fintype I] in
theorem first_diff (s : Finset I) (x y : I → ℝ) (lo : ∀ i, 0 ≤ x i)
    (le : ∀ i, x i ≤ y i) :
    (∏ i ∈ s, y i) - ∏ i ∈ s, x i ≤
      ∑ i ∈ s, (y i-x i) * ∏ j ∈ s.erase i, y j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s g h =>
    rw [prod_insert g,prod_insert g,sum_insert g,erase_insert g]
    have u : ∑ j ∈ s, (y j-x j)*(∏ k ∈ (insert i s).erase j, y k) =
        y i * ∑ j ∈ s, (y j-x j)*(∏ k ∈ s.erase j, y k) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [erase_insert_of_ne (show i ≠ j by rintro rfl;contradiction),
        prod_insert (notMem_mono (erase_subset _ _) g)]
      ring
    rw [u]
    have a := prod_le_prod₀ (s:=s) (f:=x) (g:=y) (fun j _ => lo j) (fun j _ => le j)
    linarith only [mul_le_mul_of_nonneg_left h ((lo i).trans (le i)),
      mul_le_mul_of_nonneg_left a (sub_nonneg.mpr (le i))]

theorem second_diff (x y b : I → ℝ) (lo : ∀ i, 0 ≤ x i) (le : ∀ i, x i ≤ y i)
    (hi : ∀ i, y i ≤ 1) (hb : ∀ i, b i ≤ y i-x i) :
    (∏ i, y i) - ((∏ i, x i) + ∑ i, b i * ∏ j ∈ univ.erase i, x j) ≤
      (∑ i, (y i-x i))^2 + ∑ i, (y i-x i-b i) := by
  rw [← sub_sub]
  refine (sub_le_sub_right (first_diff univ x y lo le) _).trans ?_
  rw [← sum_sub_distrib,pow_two,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have a := prod_le_one₀ (s:=univ.erase i) (f:=x)
    (fun j _ => lo j) (fun j _ => (le j).trans (hi j))
  have u := (perturb (univ.erase i) x y lo le hi).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => sub_nonneg.mpr (le j)))
  linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr (hb i)),
    mul_le_mul_of_nonneg_left u (sub_nonneg.mpr (le i))]

theorem punctured (g : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    ∏ j, g (skipAt i j) = ∏ j ∈ univ.erase i, g j := by
  apply prod_bij (fun j _ => skipAt i j)
  · exact fun j _ => mem_erase.mpr ⟨skipAt_ne _ _,mem_univ _⟩
  · exact fun _ _ _ _ h => skipAt_inj _ h
  · intro j h
    obtain ⟨k,t⟩ := (slot_or_cut i j).resolve_left (mem_erase.mp h).1
    exact ⟨k,mem_univ _,t⟩
  · exact fun _ _ => rfl
