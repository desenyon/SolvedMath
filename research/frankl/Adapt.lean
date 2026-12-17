import Relabel

/-! The share 1/2^d attains the half threshold for every number of blocks.
The inequality holds for all increasing tests with one choice of the laws. -/
open Finset
namespace Frankl.Palette
noncomputable section
variable {d n : ℕ}

theorem gain {w : Target d n → ℝ} (m : Mass (rows (F d n)) w) (j : Fin d) :
    2*w (base d n) ≤ score (rows (F d n)) w (some (pt d n)) +
      factor d * score (rows (F d n)) w (some (ordinary n j)) := by
  have pay := payout (pull m) j
  have le : w (base d n) ≤ (w ∘ lift) (hub d n) := m.inc (base_below d n)
  have a : sign (pt d n) (red d n) = 1 := by simp [sign,pt]
  have b : sign (ordinary n j) (red d n) = -1 := by simp [sign,ordinary]
  rw [score_lift,score_lift,a,b]
  push_cast
  unfold factor at *
  linarith only [pay,mul_le_mul_of_nonneg_left le
    (show 0 ≤ (2:ℝ)^d from pow_nonneg (by norm_num) _)]

def Works (d n : ℕ) (t : ℝ) : Prop :=
  ∃ q p, Common (rows (B d n)) q ∧ Common (rows (P d n)) p ∧
    ∀ w, Mass (rows (F d n)) w →
      0 ≤ t * mean (ground (rows (B d n))) q (fun y => score (rows (F d n)) w (some y)) +
      (1-t) * mean (ground (rows (P d n))) p (fun y => score (rows (F d n)) w (some y))

theorem adaptive (j : Fin d) (n : ℕ) : Works d n (1/(2:ℝ)^d) := by
  refine ⟨atom (pt d n),atom (ordinary n j),b_law d n,p_law n j,?_⟩
  intro w m
  have b : pt d n ∈ ground (rows (B d n)) := by simp [b_ground,pt]
  have p : ordinary n j ∈ ground (rows (P d n)) := by simp [p_ground]
  rw [atom_mean b,atom_mean p]
  have k := (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (m.pos _)).trans (gain m j)
  unfold factor at k
  have t : 0 < (2:ℝ)^d := by positivity
  apply nonneg_of_mul_nonneg_left _ t
  rw [add_mul,mul_right_comm,mul_right_comm (1-1/(2:ℝ)^d),sub_mul,
    div_mul_cancel₀ _ t.ne',one_mul,one_mul]
  exact k

theorem Counter.fails {t : ℝ} (c : Counter d n t) : ¬ Works d n t := by
  rintro ⟨q,p,b,l,h⟩
  have v := c.loss q p b.toLaw l.toLaw
  simp only [funext (gap_score d n)] at v
  exact v.not_ge (h (fun _ => 1) ⟨fun _ => zero_le_one,fun _ _ _ => le_rfl⟩)
end
end Frankl.Palette
