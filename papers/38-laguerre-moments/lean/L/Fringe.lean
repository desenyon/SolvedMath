module
public import L.Shelter
public import L.Zoom
@[expose] public section
noncomputable section
namespace Lag.Pack
open Wide Cert Real Set

theorem veil {p b : ℝ} (hp : p ∈ Ioo (-1) 1) (hb : b ∈ Ioo 0 π)
    (ha : 32 ≤ meridian p b) :
    |fog p b| ≤ 1/274877906944 ∧ |meridian p b*fog p b| ≤ 1/274877906944 ∧
      |fog p b*fall p b| ≤ 1/274877906944 ∧
      |ratioQ p b*ratioQ p b*fall p b-1/16*ratioQ p b| ≤ 1/512 := by
  let a := meridian p b
  have hh : 0 < a := by unfold a;linarith
  have he := tiny_exp ha
  have hd : 0 < fog p b := he.1
  have hg : 0 < meridian p b*fog p b := mul_pos hh hd
  obtain ⟨hl,hr⟩ := fall_bounds hp hb ha
  have hj : 0 < ratioQ p b := one_div_pos.mpr hh
  have hk : 0 ≤ fall p b := nonneg_of_mul_nonneg_right hl hj
  have hu : ratioQ p b ≤ 1/32 := one_div_le_one_div_of_le (by norm_num) ha
  have h₁ : meridian p b*fog p b ≤ 1/274877906944 := he.2
  rw [abs_of_pos hd,abs_of_pos hg,abs_of_nonneg (mul_nonneg hd.le hk)]
  refine ⟨by nlinarith,h₁,?_,?_⟩
  · have hm := mul_le_mul_of_nonneg_left (hr.trans (show (1:ℝ)/8 ≤ 1 by norm_num)) hg.le
    have hn : meridian p b*fog p b*(ratioQ p b*fall p b) = fog p b*fall p b := by
      have ho : 0 < meridian p b := hh
      rw [ratioQ];field_simp
    rw [hn,mul_one] at hm
    exact hm.trans h₁
  rw [abs_le,mul_assoc]
  constructor <;> nlinarith [mul_nonneg hj.le hl,mul_le_mul_of_nonneg_left hr hj.le]

variable {s : ℕ → ℝ} (hs : Model keep s)
include hs
theorem rep_tiny {x : ℝ} (h : |x| ≤ 1/274877906944) : Rep s tiny x := by
  refine (rep_zero hs).enlarge (fun _ => ?_)
  rw [sub_zero,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  norm_num [scale]
  linarith

theorem rep_quiet {p b : ℝ} {a : Box} (ha : Rep s a (ratioQ p b))
    (h : |ratioQ p b*ratioQ p b*fall p b-1/16*ratioQ p b| ≤ 1/512) :
    Dual s ⟨a,Ball.bump (fixed 1 16*a) (scale/512)⟩ (qJet p b) := by
  have hn : Rep s (fixed 1 16) (1/16) := by
    simpa using rep_fixed hs (m:=1) (n:=16) (by decide) (by decide)
  refine ⟨ha,(hn.mul hs ha).enlarge (fun _ => ?_)⟩
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  norm_num [scale,qJet]
  linarith
end Lag.Pack
