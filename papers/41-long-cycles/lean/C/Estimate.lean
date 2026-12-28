module
public import C.Alternating

@[expose] public section
noncomputable section
namespace LongCycles
open Finset Real
variable {p : ℕ} [NeZero p] {z e : Fin p → ℝ}

def Short (e z : Fin p → ℝ) := ∀ i, 0 ≤ z i*z (i+1) →
  weight z i + weight z (i+1) ≤ 1 → e i ≤ 1/2

theorem short_bound (hp : 7 ≤ p) (ho : Odd p) (hl : Short e z)
    (he : ∀ i, 0 ≤ e i) (he' : ∀ i, e i ≤ 1)
    (hz : ∀ i, |z i| < 0.89) (hs : (∑ i, weight z i) < 2) :
    ∏ i, e i ≤ 1/2 := by
  obtain ⟨i,hi⟩ := same_side ho z
  have hj : i+1 ≠ i := by
    intro h
    have ht : (1:Fin p) = 0 := add_left_cancel (h.trans (add_zero i).symm)
    have hv := congrArg Fin.val ht
    simp [Nat.mod_eq_of_lt (show 1 < p by omega)] at hv
  have hm (j) : 1/5 ≤ weight z j := by
    unfold weight
    nlinarith [sq_abs (z j),abs_nonneg (z j),hz j]
  have h0 := mem_univ i
  have h1 := mem_erase.mpr ⟨hj,mem_univ (i+1)⟩
  rw [← add_sum_erase _ _ h0,← add_sum_erase _ _ h1] at hs
  have h2 := sum_le_sum (s := (univ.erase i).erase (i+1)) (fun j _ => hm j)
  rw [sum_const,card_erase_of_mem h1,card_erase_of_mem h0,card_univ,Fintype.card_fin,nsmul_eq_mul] at h2
  have h3 : (5:ℝ) ≤ ↑(p-1-1) := by exact_mod_cast (show 5 ≤ p-1-1 by omega)
  rw [← mul_prod_erase _ _ h0]
  apply (mul_le_of_le_one_right (he i) ?_).trans (hl i hi (by linarith))
  exact prod_le_one₀ (fun j _ => he j) (fun j _ => he' j)

theorem low_bound (hp : 7 ≤ p) (ho : Odd p) (hl : Short e z)
    (he : ∀ i, 0 ≤ e i) (he' : ∀ i, e i ≤ 1)
    (hz : ∀ i, |z i| ≤ 1) (hw : ∀ i, 0 ≤ weight z i) (hc : Tilt e z)
    (hs : (∑ i, weight z i) < 2) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/8) :
    amp (weight z) u * ∏ i, e i ≤ 0.698 := by
  by_cases h : ∀ i, |z i| < 0.89
  · have h1 := short_bound hp ho hl he he' h hs
    have h2 : amp (weight z) u ≤ 5/4 := by linarith [amp_le hw hu]
    exact (mul_le_mul h2 h1 (prod_nonneg fun i _ => he i) (by norm_num)).trans (by norm_num)
  push Not at h
  obtain ⟨k,hk⟩ := h
  have ht := telescope ho he hz hc k (t := 1/3) (v := 1/8) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have h0 := den_pos hw (show (0:ℝ) ≤ 1/8 by norm_num)
  have hh : (∏ i, e i)/den (weight z) (1/8) ≤ 211/389 := by
    refine ht.trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  have H := mul_le_mul (amp_low hw hs hu hu') hh
    (div_nonneg (prod_nonneg fun i _ => he i) h0.le) (by norm_num)
  rw [mul_assoc, mul_div_cancel₀ _ h0.ne'] at H
  exact H.trans (by norm_num)

theorem estimate (hp : 7 ≤ p) (ho : Odd p) (hl : Short e z)
    (he : ∀ i, 0 ≤ e i) (he' : ∀ i, e i ≤ 1)
    (hz : ∀ i, |z i| ≤ 1) (hc : Tilt e z)
    (hr : ∏ i, e i ≤ K p) {u : ℝ} (hu : 0 ≤ u) :
    amp (weight z) u * ∏ i, e i ≤ K p := by
  have hw (i) : 0 ≤ weight z i := by
    unfold weight
    nlinarith [sq_abs (z i),abs_nonneg (z i),hz i]
  have h0 := prod_nonneg (s := univ) (fun i _ => he i)
  by_cases hs : 2 ≤ ∑ i, weight z i
  · have h1 : amp (weight z) u ≤ 1 := by
      rw [amp,div_le_iff₀ (den_pos hw hu)]
      nlinarith [den_ge hw hu]
    exact (mul_le_of_le_one_left h0 h1).trans hr
  obtain ⟨k,_,hk⟩ := exists_min_image univ (weight z) univ_nonempty
  obtain ⟨v,hv,hm,ha⟩ := reduce hp (hw k) (fun i => hk i (mem_univ _)) (lt_of_not_ge hs) hu
  apply (mul_le_mul_of_nonneg_right ha h0).trans
  apply le_trans _ (K_lower hp ho)
  by_cases h : v ≤ 1/8
  · exact low_bound hp ho hl he he' hz hw hc (lt_of_not_ge hs) hv h
  let t := √(v/(1+v))
  have ht : 0 ≤ t := sqrt_nonneg _
  have h2 : t^2 = v/(1+v) := sq_sqrt (by positivity)
  have ht' : t < 1 := by
    have : t^2 < 1 := by rw [h2,div_lt_iff₀ (by positivity)]; linarith
    nlinarith
  have ht1 : 1/3 ≤ t := by
    have : 1/9 ≤ t^2 := by rw [h2,le_div_iff₀ (by positivity)]; linarith
    nlinarith
  have ht2 : v*(1-t^2) = t^2 := by rw [h2]; field_simp; ring
  have hb := telescope ho he hz hc k ht ht' hv ht2
  unfold weight at hm
  rw [← sq_abs (z k)] at hm
  have H := high ht1 ht' hv ht2 (abs_nonneg (z k)) hm
  rw [amp,div_mul_eq_mul_div, mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1+2*v)).trans H
