import Frontiers.FixedLower
/-! Fixed-palette asymptotics, with a two-sided relative error bound. -/
noncomputable section
namespace Palette
open Real Filter Topology

theorem fixed_palette (C : Type) [Fintype C] [DecidableEq C] [Nonempty C]
    (hq : 2 ≤ Fintype.card C) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ k : ℕ in atTop,
      |B C k / scale (Fintype.card C) (k*Fintype.card C) - 1| ≤ A * (log k / k) := by
  let q := Fintype.card C
  obtain ⟨A,hA,t⟩ := fixed_upper C hq
  have p : 0 ≤ Cube.penalty q := by unfold Cube.penalty;positivity
  refine ⟨A + Cube.penalty q,by positivity,?_⟩
  have u := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)
  filter_upwards [t,u,eventually_ge_atTop 1,eventually_ge_atTop (2*peak q)] with k a b hk l
  change 1 ≤ log (k:ℝ) at b
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk)
  have z : 0 < scale q (k*q) := by
    have e := term_pos hq (peak q)
    unfold scale q;positivity
  have m := Cube.fixed_lower C hq hk l
  have r := (le_div_iff₀ z).mpr ((mul_comm _ _).le.trans m)
  have w := (div_le_iff₀ z).mpr (a.trans_eq (mul_comm _ _))
  have f : Cube.penalty q / k ≤ (A+Cube.penalty q) * (log k / k) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith) kp.le
  have g : 0 ≤ Cube.penalty q * (log k / k) :=
    mul_nonneg p (div_nonneg (by linarith) kp.le)
  unfold q at *
  exact abs_le.mpr ⟨by linarith only [r,f],by linarith only [w,g]⟩

lemma binary_term : term 2 (peak 2) = 3/2 := by
  have t : peak 2 = 2 := by
    unfold peak
    refine le_antisymm (Nat.ceil_le.mpr ?_) (Nat.lt_ceil.mpr ?_ : 1 < _)
    · norm_num;exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    · norm_num;exact Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [t,term,Real.sq_sqrt (by positivity)]
  norm_num [Nat.choose]

lemma binary_scale (k : ℕ) (hk : 1 ≤ k) :
    scale 2 (k*2) = 3 * 2^(k-1) / √(π*k) := by
  rw [scale_eq (by decide) (by omega),binary_term]
  push_cast
  rw [show (k:ℝ)*2/2=k by ring, show (2:ℝ)/2 = 1 by norm_num,
    show ((2:ℝ)-1)/2=1/2 by norm_num,Real.rpow_one,Real.rpow_natCast,← Real.sqrt_eq_rpow,
    show 2*π*((k:ℝ)*2) = (2:ℝ)^2*(π*k) by ring,Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]
  have e : (2:ℝ)^k = 2^(k-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hk]
  rw [e];ring

theorem binary_palette :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ k : ℕ in atTop,
      |B Bool k / (3 * 2^(k-1) / √(π*k)) - 1| ≤ A * (log k / k) := by
  obtain ⟨A,p,h⟩ := fixed_palette Bool (by decide)
  refine ⟨A,p,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with k b hk
  rw [← binary_scale k hk];exact b
end Palette
