module
public import WebSeparation

@[expose] public section
noncomputable section
namespace Independent
open Matrix Finset Real Web

variable {p q r : ℕ}

def positive (P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) : Prop :=
  P.IsSymm ∧ (∀ i j, 0 < P i j) ∧
    ∃ h : P.IsHermitian, (univ.filter fun i => 0 < h.eigenvalues i).card ≤ 1

def bound : ℝ := exp (8 * (2 * ∫ t in (0:ℝ)..π/4, log (2*cos t))/π) / 4

def factor (p q r : ℕ) : ℝ :=
  (∏ i : Fin q, (1 - cos (2*π*(((r+1+i.val : ℕ) : ℝ)/p)))) ^
    ((p:ℝ)/(2*q*((r:ℝ)+1)))

def ratio (r : ℕ) (P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) : ℝ :=
  ((∏ i : Fin p, ∏ j ∈ univ.filter (fun j : Fin p =>
      i < j ∧ r < min (j.val-i.val) (p-(j.val-i.val))), P (.inl i) (.inl j)) *
    (∏ i : Fin q, ∏ j ∈ univ.filter (i < ·), P (.inr i) (.inr j)) *
    (∏ i : Fin q, (P (.inr i) (.inr i))^(r+1)) /
    (∏ i : Fin p, ∏ j : Fin q, P (.inl i) (.inr j))) ^
    (1 / ((q:ℝ)*((r:ℝ)+1)))

theorem factor_eq (p q r : ℕ) : factor p q r = regular p q r := by
  unfold factor regular
  rw [← Fin.prod_univ_eq_prod_range]
  congr 1
  apply prod_congr rfl
  intro i _
  unfold chord
  push_cast
  rw [mul_div_assoc]

theorem ratio_eq (P : Mat (Ix p q)) (r : ℕ) :
    ratio r P = quotient r P ^ (1 / ((q:ℝ)*((r:ℝ)+1))) := by
  have he (i : Fin p) :
      (∏ j ∈ univ.filter (i < ·), restricted r P i j) =
      ∏ j ∈ univ.filter (fun j : Fin p => i < j ∧
        r < min (j.val-i.val) (p-(j.val-i.val))), P (.inl i) (.inl j) := by
    unfold restricted
    rw [← prod_filter,filter_filter]
    apply prod_congr _ (fun _ _ => rfl)
    ext j
    simp only [mem_filter,mem_univ,true_and,Web.row,Fin.lt_def]
    unfold offset
    split_ifs <;> omega
  simp_rw [ratio,quotient,triangle,he,prod_pow]

theorem separation :
    (∀ p q r : ℕ, 2 ≤ q → 1 ≤ r → p = q + 2*r + 1 → factor p q r < bound) ∧
    (∀ N : ℕ, ∃ p q r : ℕ, N ≤ r ∧ N ≤ q ∧ 1 ≤ r ∧ 2 ≤ q ∧ p = q + 2*r + 1 ∧
      ∃ P : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ, positive P ∧ P.rank ≤ 3 ∧
        bound < ratio r P) := by
  constructor
  · intro p q r hq _ hp
    rw [factor_eq]
    exact regular_lt hp hq
  · intro N
    obtain ⟨p,q,r,h1,h2,h3,h4,h5,P,⟨h,hP,ht⟩,hR,hs⟩ := actual_gt N
    refine ⟨p,q,r,h1,h2,h3,h4,h5,P,⟨?_,h,hP,card_le_one.mpr ?_⟩,hR,?_⟩
    · ext i j; simpa using hP.apply i j
    · exact fun i hi j hj => ht i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
    · rw [ratio_eq]
      exact hs
