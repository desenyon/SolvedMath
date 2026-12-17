import Surplus

/-! The spare rows give a lower bound at the row consisting of all red elements. -/
open Finset
namespace Frankl.Palette
noncomputable section
variable {d n : ℕ}

def hub (d n : ℕ) : Node d n := ⟨red d n,b_sub d n (by simp [B])⟩

theorem payout {w : Node d n → ℝ} (m : Mass (rows (P d n)) w) (j : Fin d) :
    (2:ℝ)^d*w (hub d n) ≤ score (rows (P d n)) w (pt d n) +
    factor d * score (rows (P d n)) w (ordinary n j) := by
  let S := (univ : Finset (Finset (Fin d))).image (spare n)
  let g (b : Node d n) := rest j b * w b
  have lp (b : Node d n) : 0 ≤ g b := mul_nonneg (rest_nonneg j b) (m.pos b)
  have p : (2:ℝ)^d*w (hub d n) ≤ ∑ b ∈ S,g b := by
    unfold S
    rw [sum_image (spare_inj n).injOn]
    calc
      _ = ∑ _ : Finset (Fin d),w (hub d n) := by simp [sum_const,nsmul_eq_mul]
      _ ≤ _ := sum_le_sum (fun s _ => (m.inc (show rows (P d n) (hub d n) ⊆
        rows (P d n) (spare n s) from subset_union_left)).trans
        (le_mul_of_one_le_left (m.pos _) (spare_credit j n s)))
  have q := p.trans (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => lp i))
  have r := count_cost m (pt d n) fill enlarged
  have z := count_cost m (ordinary n j) (blueMap j) (fun i => subset_insert _ _)
  refine q.trans ?_
  simp only [g,rest,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  exact add_le_add r (mul_le_mul_of_nonneg_left z (factor_pos d))
end
end Frankl.Palette
