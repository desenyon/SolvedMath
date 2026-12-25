module
public import Extreme.Rate
public import Extreme.Ordinary

@[expose] public section
noncomputable section
namespace Extreme
open Filter Real Topology

theorem eventual_lower {c : ℝ} (hc : c < log 2) (hc' : 0 < c) :
    ∀ᶠ n : ℕ in atTop, c < log (log (W n)) / n := by
  obtain ⟨k,hk,hs⟩ := block hc
  let a := k.centralBinom+2+2*k
  have hd := sub_pos.mpr hs
  obtain ⟨r,hr⟩ := exists_nat_gt ((c*a-log (log 2/2))/(log k.centralBinom-c*(2*k)))
  rw [div_lt_iff₀ hd] at hr
  filter_upwards [eventually_ge_atTop (k.centralBinom+2+max r 2*(2*k))] with n hn
  let m := (n-(k.centralBinom+2))/(2*k)
  have hp : 0 < 2*k := by omega
  have hm : max r 2 ≤ m := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have h0 : m*(2*k)+k.centralBinom+2 ≤ n := by
    have h : m*(2*k) ≤ n-(k.centralBinom+2) := Nat.div_mul_le_self _ _
    omega
  have h1 : n ≤ m*(2*k)+a := by
    have h : n-(k.centralBinom+2) < m*(2*k)+2*k := Nat.lt_div_mul_add hp
    unfold a
    omega
  have h1' : (n:ℝ) ≤ m*(2*(k:ℝ))+a := by exact_mod_cast h1
  have h2 : (r:ℝ) ≤ m := by exact_mod_cast (le_max_left r 2).trans hm
  have h3 := loglog_lower hk ((le_max_right r 2).trans hm) h0
  have h4 := hr.trans_le (mul_le_mul_of_nonneg_right h2 hd.le)
  have hn' : 0 < n := by omega
  rw [lt_div_iff₀ (by positivity : (0:ℝ)<n)]
  linarith [mul_le_mul_of_nonneg_left h1' hc'.le]

/-- The leading double logarithm of the worst integer threshold weight. -/
theorem sharp :
    Tendsto (fun n : ℕ => log (log (W n)) / n) atTop (𝓝 (log 2)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨c,hc,hl⟩ := exists_between (max_lt hb (Real.log_pos (by norm_num : (1:ℝ)<2)))
    obtain ⟨ha,hp⟩ := max_lt_iff.mp hc
    exact (eventual_lower hl hp).mono (fun _ h => ha.trans h)
  intro b hb
  have hz : Tendsto (fun n : ℕ => log 2 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hh := loss.add hz
  rw [add_zero] at hh
  filter_upwards [eventually_gt_atTop 0,hh.eventually_lt_const (sub_pos.mpr hb)] with n hn h
  have hp : 0 < (n:ℝ) := by positivity
  have hu := div_le_div_of_nonneg_right (loglog_upper n hn) hp.le
  rw [add_div,add_div,mul_div_cancel_left₀ _ hp.ne'] at hu
  exact hu.trans_lt (by linarith)

end Extreme
