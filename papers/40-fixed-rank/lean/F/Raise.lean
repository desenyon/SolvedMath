module
public import F.Envelope

@[expose] public section
noncomputable section
namespace Fixed
open MeasureTheory Real Set Filter Topology

def base (p : ℕ) (v : ℝ) := exp (-v) * v ^ shape p / Gamma (shape p + 1)

theorem base_eq (p : ℕ) {v : ℝ} (hv : 0 < v) :
    base p v = g (p+2) v ∧ base p v = g p v * v / shape p := by
  have hs : shape (p+2) = shape p + 1 := by unfold shape; push_cast; ring
  rw [base,g_alt _ _ hv,g_alt _ _ hv,hs,add_sub_cancel_right]
  refine ⟨rfl,?_⟩
  rw [Gamma_add_one (shape_pos _).ne',rpow_sub_one hv.ne']
  have hh := shape_pos p
  have hg := Gamma_pos_of_pos hh
  field_simp

theorem base_deriv (p : ℕ) (v : ℝ) (hv : 0 < v) :
    HasDerivAt (base p) (g p v - g (p+2) v) v := by
  have h := (((hasDerivAt_neg v).exp).mul (hasDerivAt_rpow_const (p := shape p)
    (Or.inl hv.ne'))).div_const (Gamma (shape p+1))
  have hp := shape_pos p
  have hg := Gamma_pos_of_pos hp
  convert h using 1
  · rfl
  rw [← (base_eq p hv).1, base,g_alt _ _ hv,Gamma_add_one hp.ne']
  field_simp
  ring

theorem damp_deriv (x v : ℝ) (hv : 0 < v) :
    HasDerivAt (damp x) (damp x v * (x^2/v^2)) v := by
  simpa [damp,neg_div] using!
    (((hasDerivAt_const v (x^2)).div (hasDerivAt_id' v) hv.ne').neg.exp)

theorem base_damp_lim (p : ℕ) (x : ℝ) {l : Filter ℝ} (hl : ∀ᶠ v in l, 0 < v)
    (ht : Tendsto (base p) l (𝓝 0)) : Tendsto (base p * damp x) l (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [hl] with v hv
    rw [Pi.mul_apply,(base_eq p hv).1]
    exact mul_nonneg (g_nonneg _ _) (damp_range _ hv).1
  · filter_upwards [hl] with v hv
    rw [Pi.mul_apply,(base_eq p hv).1]
    exact mul_le_of_le_one_right (g_nonneg _ _) (damp_range _ hv).2

theorem base_zero (p : ℕ) : Tendsto (base p) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (base p) :=
    (continuous_neg.rexp.mul (continuous_rpow_const (shape_pos p).le)).div_const _
  have he : base p 0 = 0 := by simp [base,zero_rpow (shape_pos p).ne']
  have h : Tendsto (base p) (𝓝[>] 0) (𝓝 (base p 0)) := hc.continuousWithinAt
  rwa [he] at h

theorem base_inf (p : ℕ) : Tendsto (base p) atTop (𝓝 0) := by
  unfold base
  simpa [mul_comm] using
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (shape p) 1 one_pos).div_const (Gamma (shape p+1))

theorem heat_range {q : ℝ} (hq : 0 ≤ q) : exp (-q) * q ∈ Icc (0:ℝ) 1 := by
  rw [exp_neg,inv_mul_eq_div]
  exact ⟨by positivity,(div_le_one (exp_pos _)).mpr (by linarith [add_one_le_exp q])⟩

def delta (p : ℕ) (x v : ℝ) := g p v * (damp x v * (x^2/v)) / shape p

theorem mass_step (p : ℕ) (x : ℝ) :
    mass (p+2) x - mass p x = ∫ v in Ioi 0, delta p x v := by
  have he (v : ℝ) (hv : 0 < v) :
      base p v * (damp x v * (x^2/v^2)) = delta p x v := by
    rw [(base_eq p hv).2,delta]
    field_simp
  have hi : IntegrableOn (base p * (fun v => damp x v * (x^2/v^2))) (Ioi 0) := by
    have ht := (g_weight (f := fun v => damp x v * (x^2/v)) p
      (by unfold damp; fun_prop) (fun v hv => heat_range (by positivity))).div_const (shape p)
    apply ht.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact (he v hv).symm
  have hq (p : ℕ) := g_weight (f := damp x) p (by unfold damp; fun_prop)
    (fun _ => damp_range x)
  have hh : IntegrableOn ((fun v => g p v - g (p+2) v) * damp x) (Ioi 0) := by
    simpa only [Pi.mul_def,sub_mul,Pi.sub_def] using (hq p).sub (hq (p+2))
  have h := integral_Ioi_mul_deriv_eq_deriv_mul (base_deriv p) (damp_deriv x) hi hh
    (base_damp_lim p x self_mem_nhdsWithin (base_zero p))
    (base_damp_lim p x (eventually_gt_atTop 0) (base_inf p))
  simp only [sub_mul] at h
  rw [setIntegral_congr_fun measurableSet_Ioi (show EqOn _ (delta p x) (Ioi 0) from he),
      integral_sub (hq p) (hq (p+2))] at h
  unfold mass; linarith
