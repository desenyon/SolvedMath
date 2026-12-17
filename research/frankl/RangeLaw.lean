import Adapt

/-! For a smaller share move the remaining red probability to the
projection. The normalized law there is safe by the projection bound. -/
open Finset
namespace Frankl.Palette
noncomputable section
variable {d n : ℕ} {t : ℝ}

def mixP (n : ℕ) (j : Fin d) (a y : ℝ) (u : U d n) :=
  (a * atom (pt d n) u + factor d * atom (ordinary n j) u) / y

theorem mixP_mean (n : ℕ) (j : Fin d) (a y : ℝ) (f : U d n → ℝ) :
    mean (ground (rows (P d n))) (mixP n j a y) f =
      (a*f (pt d n) + factor d*f (ordinary n j)) / y := by
  have b : pt d n ∈ ground (rows (P d n)) := by simp [p_ground]
  have p : ordinary n j ∈ ground (rows (P d n)) := by simp [p_ground]
  rw [← atom_mean b f,← atom_mean p f]
  simp only [mean,mixP,div_mul_eq_mul_div,add_mul,mul_assoc]
  simp only [div_eq_mul_inv,← sum_mul,
    sum_add_distrib,← mul_sum]

theorem mixP_law (n : ℕ) (j : Fin d) {a y : ℝ} (ha : 0 ≤ a) (h : a ≤ 1)
    (e : y = a + factor d) (hy : 0 < y) : Common (rows (P d n)) (mixP n j a y) := by
  refine ⟨⟨fun u => div_nonneg (add_nonneg (mul_nonneg ha ((b_law d n).pos _))
    (mul_nonneg (factor_pos d) ((p_law n j).pos _))) hy.le,?_⟩,?_⟩
  · have r := mixP_mean n j a y (fun _ => 1)
    simpa only [mean,mul_one,← e,div_self hy.ne'] using r
  intro w m
  change 0 ≤ mean _ (mixP n j a y) (score _ w)
  rw [mixP_mean]
  apply div_nonneg _ hy.le
  have k := (mul_nonneg (show (0:ℝ) ≤ 2^d by positivity) (m.pos _)).trans (payout m j)
  have p : ordinary n j ∈ ground (rows (P d n)) := by simp [p_ground]
  have z : 0 ≤ mean _ (atom (ordinary n j)) (score (rows (P d n)) w) := (p_law n j).safe _ m
  rw [atom_mean p] at z
  linarith only [mul_nonneg ha k,mul_nonneg (sub_nonneg.mpr h) (mul_nonneg (factor_pos d) z)]

theorem below (j : Fin d) (n : ℕ) (ht : 0 ≤ t) (hd : t ≤ 1/(2:ℝ)^d) :
    Works d n t := by
  let a := 1-t*(2:ℝ)^d
  let y := (1-t)*(2:ℝ)^d
  have pos : 0 < (2:ℝ)^d := by positivity
  have ha : 0 ≤ a := sub_nonneg.mpr ((le_div_iff₀ pos).mp hd)
  have au : a ≤ 1 := sub_le_self _ (mul_nonneg ht pos.le)
  have e : y = a + factor d := by unfold y a factor;ring
  have large : 1 < (2:ℝ)^d := one_lt_pow₀ (by norm_num) (Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt))
  have hy : 0 < y := e.symm ▸ add_pos_of_nonneg_of_pos ha (sub_pos.mpr large)
  refine ⟨atom (pt d n),mixP n j a y,b_law d n,mixP_law n j ha au e hy,?_⟩
  intro w m
  have b : pt d n ∈ ground (rows (B d n)) := by simp [b_ground,pt]
  rw [atom_mean b,mixP_mean]
  have k := (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (m.pos _)).trans (gain m j)
  apply nonneg_of_mul_nonneg_left _ pos
  rw [add_mul,mul_right_comm (1-t),show (1-t)*(2:ℝ)^d = y from rfl,
    mul_div_cancel₀ _ hy.ne']
  unfold a
  linarith only [k]
end
end Frankl.Palette
