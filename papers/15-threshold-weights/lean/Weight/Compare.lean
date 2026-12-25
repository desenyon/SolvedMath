module
public import Weight.Density
public import Weight.Pad

@[expose] public section
noncomputable section
namespace Weight.Colors
open Filter Topology
open scoped Classical

theorem base_pos (B K : ℕ) : 0 < base B K := by unfold base; positivity

theorem compare {d K B : ℕ} {c : ℝ} (hc : c < coeff d K B) :
    ∀ᶠ h : ℕ in atTop,
      c * scale d (base B K * 2^h) <
      Fintype.card (Index d K B) * rate d h := by
  let M : ℝ := base B K
  let I : ℝ := Fintype.card (Index d K B)
  let R (h : ℕ) := ((2:ℝ)^h)^d
  have hM : 0 < M := by unfold M; exact_mod_cast base_pos B K
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlim : c * M^d * (0 + Real.log 2) < I * (d * ((1:ℝ)-0) - 0) * Real.log 2 := by
    have hi : c * M^d < I*d := (lt_div_iff₀ (pow_pos hM _)).mp hc
    simpa using mul_lt_mul_of_pos_right hi h2
  have hn : Tendsto (fun h : ℕ => (h:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht := (((tendsto_const_nhds (x:=Real.log M)).div_atTop hn).add_const
    (Real.log 2)).const_mul (c*M^d)
  have hv : Tendsto (fun h : ℕ => (d:ℝ)/R h) atTop (𝓝 ((d:ℝ)/1^d)) ∨
      Tendsto (fun h : ℕ => (d:ℝ)/R h) atTop (𝓝 0) := by
    by_cases he : d = 0
    · left; simp [he]
    · right
      apply tendsto_const_nhds.div_atTop
      exact (tendsto_pow_atTop he).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  have hz : Tendsto (fun h : ℕ => (d:ℝ) / R h / (h:ℝ)) atTop (𝓝 0) := by
    rcases hv with hv|hv <;> exact hv.div_atTop hn
  have hr := (((((tendsto_const_nhds (x:=(1:ℝ))).sub
    ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop hn)).const_mul (d:ℝ)).sub hz).const_mul I).mul_const (Real.log 2)
  filter_upwards [ht.eventually_lt hr hlim,eventually_gt_atTop 0] with h he hh
  have hp : 0 < R h := by unfold R;positivity
  have hp' : 0 < (h:ℝ) := by positivity
  have he' := mul_lt_mul_of_pos_right he (mul_pos hp hp')
  simp only [scale,rate,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    Real.log_mul (show (base B K:ℝ) ≠ 0 from hM.ne') (by positivity : (2:ℝ)^h ≠ 0),Real.log_pow,mul_pow]
  change c * (M^d * R h * (Real.log M + h * Real.log 2)) <
    I * ((R h * d * (h - (2:ℝ)) - d) * Real.log 2)
  convert he' using 1 <;> field_simp

theorem scale_mono (d : ℕ) {m n : ℕ} (hm : 1 < m) (hn : m ≤ n) :
    scale d m ≤ scale d n := by
  have hp : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  unfold scale
  gcongr

theorem partition (K B₀ h₀ : ℕ) (hB : 0 < B₀) :
    ∀ᶠ n : ℕ in atTop, ∃ B h : ℕ, B ∈ Finset.Icc B₀ (2*(B₀+1)) ∧ h₀ ≤ h ∧
      (B+1) * 2^K * 2^h ≤ n ∧ n ≤ base B K * 2^h := by
  let t := (B₀+1) * 2^K
  have ht : 0 < t := by unfold t; positivity
  filter_upwards [eventually_ge_atTop (2^h₀*t)] with n hn
  have hl := (Nat.le_div_iff_mul_le ht).mpr hn
  let h := Nat.log 2 (n/t)
  have hlo : h₀ ≤ h := Nat.le_log_of_pow_le (by decide) hl
  have hu := Nat.pow_log_le_self 2 (show n/t ≠ 0 from (lt_of_lt_of_le (by positivity) hl).ne')
  have hv := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n/t)
  rw [pow_succ] at hv
  let p := 2^K * 2^h
  have hp : 0 < p := by unfold p; positivity
  have hlow : B₀+1 ≤ n/p := by
    rw [Nat.le_div_iff_mul_le hp]
    convert (Nat.le_div_iff_mul_le ht).mp hu using 1
    unfold p h t; ring
  have hhigh : n/p < 2*(B₀+1) := by
    rw [Nat.div_lt_iff_lt_mul hp]
    convert (Nat.div_lt_iff_lt_mul ht).mp hv using 1
    unfold p h t; ring
  refine ⟨n/p-1,h,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hlo,?_,?_⟩
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ n/p),mul_assoc]
    exact Nat.div_mul_le_self n p
  · rw [base,mul_assoc]
    exact ((Nat.div_lt_iff_lt_mul hp).mp (show n/p < n/p-1+2 by omega)).le

theorem hard_large {d : ℕ} (hd : 0 < d) (k : Kind) {c : ℝ} (hc : c < lead d) (hc0 : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Hard (Fin n) d k (Real.exp (c * scale d n)) := by
  obtain ⟨K,B₀,hB₀,hB⟩ := choose_parameters hd hc
  let S := Finset.Icc B₀ (2*(B₀+1))
  have hU : ∀ᶠ h : ℕ in atTop, ∀ B ∈ S,
      (c * scale d (base B K * 2^h) < Fintype.card (Index d K B) * rate d h) ∧
      Fintype.card (Index d K B) * d ≤ 2^K * 2^h := by
    apply (eventually_all_finset S).mpr
    intro B hb
    apply (compare (hB B (Finset.mem_Icc.mp hb).1)).and
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually
      (eventually_ge_atTop (Fintype.card (Index d K B) * d))] with h hh
    exact le_trans hh (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨h₀,hu⟩ := eventually_atTop.mp hU
  filter_upwards [partition K B₀ h₀ hB₀,eventually_gt_atTop 1] with n hn hn1
  obtain ⟨B,h,hb,hh,hlo,hhi⟩ := hn
  obtain ⟨h1,h2⟩ := hu h hh B hb
  have hpos : 0 < Fintype.card (Index d K B) := by
    by_contra! hno
    have hz := Nat.eq_zero_of_le_zero hno
    rw [hz,Nat.cast_zero,zero_mul] at h1
    exact (mul_pos hc0 (scale_pos d (hn1.trans_le hhi))).asymm h1
  have hcard : Fintype.card (Vars d K B h) ≤ Fintype.card (Fin n) := by
    rw [card_vars,Fintype.card_fin]
    rw [Nat.add_mul,one_mul,Nat.add_mul] at hlo
    exact (Nat.add_le_add_left h2 _).trans hlo
  obtain ⟨f,p,hp,hr,hf⟩ := ((construction hd h hpos).hard k).pad hcard
  refine ⟨f,p,hp,hr,?_⟩
  intro a ha
  obtain ⟨x,hx⟩ := hf a ha
  exact ⟨x,le_trans (Real.exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_left (scale_mono d hn1 hhi) hc0.le).trans h1.le)) hx⟩

end Weight.Colors
