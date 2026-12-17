import Frontiers.Near
/-! Fixed-palette asymptotics, upper bound. The constant in the relative
error is independent of k. -/
noncomputable section
namespace Palette
open Ice Real Filter Topology

theorem scale_eq {q Q : ℕ} (hq : 2 ≤ q) (hQ : 0 < Q) :
    scale q Q = (q:ℝ)^((Q:ℝ)/2) * ((q:ℝ)^((q:ℝ)/2) /
      (2*π*(Q:ℝ))^(((q:ℝ)-1)/2)) * term q (peak q) := by
  have p : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have u : 0 < (Q:ℝ) := by positivity
  rw [scale,sqrt_eq_rpow,← rpow_mul_natCast p.le,show 1/(2:ℝ)*Q = (Q:ℝ)/2 by ring,
    rpow_def_of_pos p ((q:ℝ)/2),rpow_def_of_pos (by positivity : 0 < 2*π*(Q:ℝ)),
    ← exp_sub,log_mul (by positivity) u.ne']
  rw [show baseLog q Q = log q * ((q:ℝ)/2) -
      (log (2*π)+log Q)*(((q:ℝ)-1)/2) by unfold baseLog multiL;ring]
  ring

variable (C : Type) [Fintype C] [DecidableEq C] [Nonempty C]
/-- The fixed-palette upper estimate with the exact maximizing deficit. -/
theorem fixed_upper (hq : 2 ≤ Fintype.card C) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ k : ℕ in atTop,
      B C k ≤ scale (Fintype.card C) (k*Fintype.card C) * (1 + A * (log k / k)) := by
  let q := Fintype.card C
  have h : 2 ≤ (q:ℝ) := by exact_mod_cast hq
  obtain ⟨S,hS⟩ := eventually_atTop.1 (large_deficit hq)
  let a := margin q S
  have ap : 0 < a := margin_pos h
  have div : Tendsto (fun k : ℕ => k*q) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k (by unfold q;omega)) tendsto_id
  have t := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)
  refine ⟨exp 1 * a,by positivity,?_⟩
  filter_upwards [t,eventually_ge_atTop S,eventually_ge_atTop 1,
    div.eventually (scale_large hq),(log_decay a).eventually (gt_mem_nhds zero_lt_one)]
    with k hl hkS hk u small
  change 1 ≤ log (k:ℝ) at hl
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk)
  have z : 0 ≤ a * (log k / k) := mul_nonneg ap.le (div_nonneg (by linarith) kp.le)
  have m : 1 ≤ exp (a*(log k / k)) := one_le_exp_iff.mpr z
  have y := le_mul_of_one_le_right (zero_le_one.trans u) m
  refine le_trans (growth_upper C k hq (u.trans y) ?_) ?_
  · intro d hd cap
    let s := k*q-d
    have e : k*q = d+s := (Nat.add_sub_of_le cap).symm
    rcases le_total s S with l|l
    · exact small_deficit hq kp hl hkS l e
    apply le_trans _ y
    change localBound q (k*q) d ≤ scale q (k*q)
    rw [e];exact hS s l d hd
  have v := linear_exp z (le_of_lt small)
  rw [mul_assoc (exp 1)]
  exact mul_le_mul_of_nonneg_left v (zero_le_one.trans u)
end Palette
