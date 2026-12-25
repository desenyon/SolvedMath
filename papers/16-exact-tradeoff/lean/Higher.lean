module
public import Higher.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Sqrt

@[expose] public section
namespace Higher
open Filter

theorem Hard.restrict {n d D r t : ℕ} (h : Hard n d D r) (ht : t ≤ D) : Hard n d t r := by
  obtain ⟨p,s,hs,hp,hc⟩ := h
  exact ⟨p,s,hs,hp,fun c h1 => hc c (fun u hu => h1 u (ht.trans_lt hu))⟩

/-- A family indexed by n alone, including the square root range. -/
theorem root (n : ℕ) (hn : 36 ≤ n) : Hard n 1 (n.sqrt/6) (3*(n.sqrt/6)) := by
  let D := n.sqrt/6
  have hs : 6 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  have hd : 0 < D := by unfold D;omega
  have he : 36*D^2 ≤ n := by
    rw [show 36*D^2 = 6*D*(6*D) by ring,← Nat.le_sqrt]
    unfold D
    omega
  apply (linear hd he).weaken
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 12*D)).mpr
  rw [show 3*D*(12*D) = 36*D^2 by ring]
  exact he

theorem range_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ⌊(n:ℝ)^(1/2-ε)⌋₊ ≤ n.sqrt/6 := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop 6)] with n hn h
  let D := ⌊(n:ℝ)^(1/2-ε)⌋₊
  have hn' : 0 < (n:ℝ) := by positivity
  have h1 : (D:ℝ) ≤ (n:ℝ)^(1/2-ε) := Nat.floor_le (by positivity)
  have h2 : (D:ℝ)*6 ≤ (n:ℝ)^(1/2:ℝ) := by
    have he := mul_le_mul h1 h (by norm_num) (by positivity)
    rwa [← Real.rpow_add hn',sub_add_cancel] at he
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  rw [← Real.rpow_mul_natCast hn'.le,show (1/2:ℝ)*(↑(2:ℕ):ℝ) = 1 by norm_num,Real.rpow_one] at h3
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 6)).mpr
  apply Nat.le_sqrt.mpr
  rw [sq] at h3
  exact_mod_cast h3

/-- The degree range in the question of Babai, Hansen, Podolskii and Sun. -/
theorem beigel {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Hard n 1 ⌊(n:ℝ)^(1/2-ε)⌋₊ (3*(n.sqrt/6)) := by
  filter_upwards [eventually_ge_atTop 36,range_le hε] with n hn hh
  exact (root n hn).restrict hh

end Higher
