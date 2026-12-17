import LocalEdges

/-! Quantitative restrictions on a least weighted failure. Use only
integer powers to state the comparison with logarithmic density. -/
open Finset
namespace Frankl.Cube
noncomputable section
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {a : ℝ} {d k : ℕ}

theorem rate_cost (b : Least r w) (c : Capped r w a) (h : (N r)^d ≤ 2^k) :
    2 * (d:ℝ) * (((ground r).card:ℝ) * (size w - 2*a) + 2*rebates r w) ≤ (k:ℝ) * size w :=
  (mul_le_mul_of_nonneg_left (needed b c) (by positivity)).trans
    (weighted_rate b.toFailure h b.mass)

theorem strict_rate (b : Least r w) (c : Capped r w a) (dp : 0 < d) (h : (N r)^d ≤ 2^k) :
    2 * (d:ℝ) * ((ground r).card:ℝ) * (size w - 2*a) < (k:ℝ) * size w := by
  have l := mul_pos (show 0 < (d:ℝ) by exact_mod_cast dp) (saved b)
  linarith only [rate_cost b c h,l]

theorem threshold (b : Least r w) (dp : 0 < d) (h : (N r)^d ≤ 2^k) :
    ∃ y ∈ ground r,
      (2*(d:ℝ)*(ground r).card - k)*size w < 4*(d:ℝ)*(ground r).card*freq r w y := by
  obtain ⟨y,hy,m⟩ := exists_max_image _ (freq r w) b.table.has_ground
  exact ⟨y,hy,by linarith only [strict_rate b m dp h]⟩

theorem many_rows (b : Least r w) (dp : 0 < d)
    (c : ∀ y ∈ ground r, 2 * (d:ℝ) * freq r w y ≤ ((d:ℝ)-1)*size w) :
    4^(ground r).card < (N r)^d := by
  by_contra! h
  rw [show (4:ℕ) = 2^2 by decide,← pow_mul] at h
  obtain ⟨y,hy,l⟩ := threshold b dp h
  push_cast at l
  linarith only [l,mul_le_mul_of_nonneg_left (c y hy) (Nat.cast_nonneg (α := ℝ) (ground r).card)]

theorem sparse (b : Least r w) {m : ℕ} (h : (N r)^(2*m+1) ≤ 4^(ground r).card) :
    ∃ y ∈ ground r, (m:ℝ)*size w < (2*m+1:ℝ)*freq r w y := by
  by_contra! no
  apply h.not_gt (many_rows b (by omega) ?_)
  intro y hy
  push_cast
  linarith only [no y hy]

theorem above_sevenths (b : Least r w) (h : (N r)^7 ≤ 4^(ground r).card) :
    ∃ y ∈ ground r, 3*size w < 7*freq r w y := by
  have v := sparse (m := 3) b h
  norm_num at v
  exact v

theorem above_ninths (b : Least r w) (h : (N r)^9 ≤ 4^(ground r).card) :
    ∃ y ∈ ground r, 4*size w < 9*freq r w y := by
  have v := sparse (m := 4) b h
  norm_num at v
  exact v
end
end Frankl.Cube
