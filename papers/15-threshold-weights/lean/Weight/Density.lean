module
public import Weight.Asymptotic

@[expose] public section
noncomputable section
namespace Weight.Colors
open Filter Topology
open scoped Classical

def density (d K : ℕ) : ℝ := (Fintype.card (Code d K):ℝ) * 2 / ((2:ℝ)^K)^d

theorem density_bound (d K : ℕ) :
    1 - (((2:ℝ)^d - 1) / 2^d)^K ≤ density d K := by
  have h1 : 1 ≤ 2^d := Nat.one_le_pow _ _ (by decide)
  have hc := count (d:=d) (K:=K)
  have h : (((2:ℝ)^d)^K) ≤ (Fintype.card (Code d K):ℝ) * 2 +
      ((2:ℝ)^d - 1)^K := by
    have hh := Nat.cast_le (α:=ℝ) |>.mpr hc
    simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_sub h1,Nat.cast_one,
      Nat.cast_ofNat] using hh
  have he : ((2:ℝ)^K)^d = (2^d)^K := by rw [← pow_mul,mul_comm, pow_mul]
  rw [density,div_pow,he,sub_le_iff_le_add,← add_div,le_div_iff₀ (by positivity),one_mul]
  exact h

def base (B K : ℕ) := (B+2)*2^K

def coeff (d K B : ℕ) : ℝ :=
  (Fintype.card (Index d K B):ℝ) * d / (base B K:ℝ)^d

theorem coeff_limit (d K : ℕ) :
    Tendsto (coeff d K) atTop (𝓝 (lead d * density d K)) := by
  let A := (Fintype.card (Code d K):ℝ) * d / ((2:ℝ)^K)^d
  have hh := ((lim_choose d).mul ((tendsto_natCast_div_add_atTop (2:ℝ)).pow d)).mul_const A
  rw [one_pow,mul_one,show 1/(d.factorial:ℝ) * A = lead d * density d K by
    unfold A lead density;ring] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with B hB
  simp only [coeff,card_index,base,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,
    A,div_pow,mul_pow]
  field_simp

theorem choose_parameters {d : ℕ} (hd : 0 < d) {c : ℝ} (hc : c < lead d) :
    ∃ K B₀ : ℕ, 0 < B₀ ∧ ∀ B ≥ B₀, c < coeff d K B := by
  let x := ((2:ℝ)^d - 1) / 2^d
  have hp : 0 ≤ x := div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by positivity)
  have hx : x < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h := ((tendsto_const_nhds (x:=(1:ℝ))).sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one hp hx)).const_mul (lead d)
  rw [sub_zero,mul_one] at h
  obtain ⟨K,hK⟩ := (h.eventually (lt_mem_nhds hc)).exists
  have he : c < lead d * density d K :=
    lt_of_lt_of_le hK (mul_le_mul_of_nonneg_left (density_bound d K) (lead_pos hd).le)
  obtain ⟨B,hB⟩ := eventually_atTop.mp ((coeff_limit d K).eventually (lt_mem_nhds he))
  exact ⟨K,B+1,by omega,fun b hb => hB b (by omega)⟩

end Weight.Colors
