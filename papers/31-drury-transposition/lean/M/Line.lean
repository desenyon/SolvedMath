module
public import M.Near

@[expose] public section
noncomputable section
namespace Transposition
open Real Finset MeasureTheory Modulus

variable {I : Type} [Fintype I]

theorem excess (a : I → ℂ) {k : ℝ} (hk : 1 ≤ k) {z : ℂ} (hd : ∀ i, 0 < gaps a z i) :
    mass (roots a) z * (∑ i, 1 / gaps a z i) ≤
    mass (roots a) z * capped k (gaps a z) +
      exp (2*k) * orbit (shield (roots a) k) √(2*k) z := by
  have hp : 0 < k := zero_lt_one.trans_le hk
  by_cases hb : ∃ i, gaps a z i ≤ k
  · obtain ⟨i,hi⟩ := hb
    have hx : roots a (a i) = 0 := prod_eq_zero (mem_univ i) (sub_self _)
    have h := mul_le_mul_of_nonneg_left (total_near _ hd hk) (mass_pos (roots a) z)
    rw [mul_add] at h
    exact h.trans (add_le_add le_rfl ((mirror_bound a hd (by positivity : 0 < 2*k)).trans
      (mul_le_mul_of_nonneg_left (nearby (poly_roots a) hp hx hi) (exp_pos _).le)))
  · push Not at hb
    have e : capped k (gaps a z) = ∑ i, 1/gaps a z i :=
      sum_congr rfl fun i _ => cap_hi (hd i) (hb i).le
    rw [e]
    exact le_add_of_nonneg_right (mul_nonneg (exp_pos _).le
      (circleAverage_nonneg_of_nonneg fun _ _ => shield_pos _ _ _))

def rate (n k : ℕ) := log n - log k + 11

theorem root_bound (a : I → ℂ) {k n : ℕ} (h : Fintype.card I ≤ n) (hk : 1 ≤ k)
    (hkn : k ≤ n) (hs : 10 * exp (22*k) ≤ rate n k) :
    Bound (fun z => mass (roots a) z * ∑ i, 1 / gaps a z i)
      (rate n k * energy (marked (roots a))) := by
  let p := roots a
  have hp := poly_roots a
  have ht : (1:ℝ) ≤ k := by exact_mod_cast hk
  have ht' : (0:ℝ) < k := zero_lt_one.trans_le ht
  obtain ⟨i,e⟩ := orbit_law (shield_cont hp k) (shield_int hp k) √(2*k)
  have b := (cap_bound hp.int h hk hkn).add
    ((Bound.direct i).scale (exp_pos (2*k)).le)
  apply b.mono
  · filter_upwards [gaps_ae a] with z hd using excess a ht hd
  · rw [e]
    have h₁ := shield_cost hp ht'
    have h₂ := mul_le_mul_of_nonneg_right hs (energy_pos (variation p))
    have h₃ := mul_le_mul_of_nonneg_right ((div_le_one ht').mpr ht) (energy_pos p)
    have h₄ := mul_le_mul_of_nonneg_left hp.gap
      (show 0 ≤ rate n k from le_trans (by positivity) hs)
    change _ * energy p + _ ≤ _
    unfold p rate at *
    linarith only [h₁,h₂,h₃,h₄]

end Transposition
