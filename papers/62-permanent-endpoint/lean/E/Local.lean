module
public import E.Flat

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Equiv Real
open scoped Classical

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]

omit [AddCommGroup G] [Fintype G] in
theorem project_charge (S : Finset I) (p : G → I) (z : G) {r : ℝ}
    (hr : 0 < r) (hs : r^2 = S.card) :
    ∑ i ∈ S, (1/r + r * ind (p z = i)) ≤ 2*r := by
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← hs]
  have e : ∑ i ∈ S, ind (p z = i) ≤ 1 := by
    have h := sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (f:=fun i => ind (p z = i)) (fun i _ _ => ind_nonneg _)
    exact h.trans_eq (by simp [ind])
  rw [show r^2 * (1/r) = r by field_simp]
  linarith only [mul_le_mul_of_nonneg_left e hr.le]

theorem neighbor_energy (v : I → G) (S : Finset I) (p : G → I)
    (hp : ∀ i ∈ S, ∀ a b, v b = v a + v i → p (v a) = i ∨ p (v b) = i)
    {r : ℝ} (hr : 0 < r) (hs : r^2 = S.card) :
    ∑ i ∈ S, ∑ z, hist v z * hist v (z+v i) ≤ 2*r*hits v := by
  let W (i : I) (z : G) := (1/r+r*ind (p z = i)) * (hist v z)^2
  have q (i : I) (z : G) : (hist v z)^2/r ≤ W i z := by
    unfold W
    have h := mul_nonneg (mul_nonneg hr.le (ind_nonneg (p z = i))) (sq_nonneg (hist v z))
    rw [div_eq_inv_mul,one_div]
    linarith only [h]
  have u (i : I) (z : G) (h : p z = i) : r*(hist v z)^2 ≤ W i z := by
    unfold W
    rw [yes h,mul_one]
    linarith only [mul_nonneg (one_div_pos.mpr hr).le (sq_nonneg (hist v z))]
  have y (a b : ℝ) : 2*a*b ≤ r*a^2 + b^2/r := by
    rw [← sub_le_iff_le_add',le_div_iff₀ hr]
    nlinarith only [sq_nonneg (r*a-b)]
  have edge (i : I) (hi : i ∈ S) (z : G) :
      2*(hist v z * hist v (z+v i)) ≤ W i z + W i (z+v i) := by
    have low := add_le_add (q i z) (q i (z+v i))
    by_cases a : hist v z = 0
    · rw [a,zero_mul,mul_zero]; exact le_trans (by positivity) low
    by_cases b : hist v (z+v i) = 0
    · rw [b,mul_zero,mul_zero]; exact le_trans (by positivity) low
    obtain ⟨a',ha⟩ := hist_witness a
    obtain ⟨b',hb⟩ := hist_witness b
    have h := hp i hi a' b' (by rw [ha,hb])
    rw [ha,hb] at h
    rcases h with h|h
    · linarith only [u i z h,q i (z+v i),y (hist v z) (hist v (z+v i))]
    linarith only [u i (z+v i) h,q i z,y (hist v (z+v i)) (hist v z)]
  have co (i : I) (hi : i ∈ S) :
      ∑ z, hist v z * hist v (z+v i) ≤ ∑ z, W i z := by
    have e := sum_le_sum (s:=univ) fun z _ => edge i hi z
    have t : ∑ z, W i (z+v i) = ∑ z, W i z := Equiv.sum_comp (Equiv.addRight (v i)) _
    rw [← mul_sum,sum_add_distrib,t] at e
    linarith only [e]
  apply (sum_le_sum co).trans
  rw [sum_comm,← hist_sum,mul_sum]
  apply sum_le_sum
  intro z _
  simp only [W,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (project_charge S p z hr hs) (sq_nonneg _)
