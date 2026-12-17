import Variance

/-! A sharp two-endpoint inequality for rounding loss.
The second moment controls the bias introduced by any factor-two distortion. -/
open Finset
namespace Frankl

theorem endpoints {a v n L : ℤ} (lo : a ≤ v) (hi : v ≤ 2*a) :
    24*n*a*(L-n) ≤ v*L^2 + 16*n*(v*L) - 8*n^2*v := by
  have h₁ := mul_nonneg (sub_nonneg.mpr lo) (sq_nonneg (L+2*n))
  have h₂ := mul_nonneg (sub_nonneg.mpr hi) (sq_nonneg (L-4*n))
  linarith only [h₁,h₂]

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
    (w : X → ℕ) (d : X → ℤ)

theorem linear_zero :
    ∑ u : I → X, (volume w u : ℤ) * (∑ i, center w d (u i)) = 0 := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun i _ => zero_mean w _ (centered w d) i

omit [DecidableEq I] in
theorem below_zero (h : bias w d < 0) (u : I → X) :
    total w * (∑ i, d (u i)) ≤ (∑ i, center w d (u i)) - (Fintype.card I : ℤ) := by
  have a : bias w d ≤ -1 := by omega
  have e := mul_le_mul_of_nonneg_left a (show 0 ≤ (Fintype.card I:ℤ) by omega)
  simp only [center,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  linarith

omit [DecidableEq I] in
theorem distortion (hp : ∀ x, 0 < w x) (bad : bias w d < 0) (u : I → X) :
    24*(Fintype.card I : ℤ)*total w*(down (volume w u)*(∑ i, d (u i))) ≤
      (volume w u:ℤ)*(∑ i, center w d (u i))^2 +
      16*(Fintype.card I:ℤ)*((volume w u:ℤ)*(∑ i, center w d (u i))) -
      8*(Fintype.card I:ℤ)^2 * (volume w u:ℤ) := by
  have p : 0 < volume w u := prod_pos fun i _ => hp (u i)
  have ⟨lo,hi⟩ := down_bounds p
  have x := endpoints (n := (Fintype.card I:ℤ)) (L := ∑ i, center w d (u i)) lo hi.le
  have m : 0 ≤ 24*(Fintype.card I:ℤ)*down (volume w u) :=
    mul_nonneg (by omega) (by omega)
  exact (le_of_eq (by ring)).trans
    ((mul_le_mul_of_nonneg_left (below_zero w d bad u) m).trans x)

theorem large_loss (hp : ∀ x, 0 < w x) (bad : bias w d < 0)
    (hd : ∀ a, d a ^ 2 = 1)
    (win : ∀ i : I, 0 ≤ ∑ u : I → X, down (volume w u)*d (u i)) :
    8*(Fintype.card I : ℤ)^2 * (∑ u : I → X, (volume w u:ℤ)) ≤
      (Fintype.card I:ℤ)*((total w ^ 2 - bias w d ^ 2) *
        ∑ u : I → X, (volume w u:ℤ)) := by
  have main : 0 ≤ ∑ u : I → X, down (volume w u) * ∑ i, d (u i) := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_nonneg fun i _ => win i
  have wp : 0 ≤ total w := sum_nonneg fun i _ => by omega
  have small := mul_nonneg (mul_nonneg (show 0 ≤ 24*(Fintype.card I:ℤ) by omega) wp) main
  have b := sum_le_sum (s := univ) fun (u : I → X) _ => distortion w d hp bad u
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    variance w d hd,linear_zero,mul_zero,add_zero] at b
  exact sub_nonneg.mp (small.trans b)
end Frankl
