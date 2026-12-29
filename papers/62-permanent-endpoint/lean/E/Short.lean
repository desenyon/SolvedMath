module
public import E.Large

@[expose] public section
noncomputable section
namespace Expo
open Finset Real
open scoped Classical
variable {F G I : Type} [Field F] [AddCommGroup G] [Fintype G] [Fintype I] [Nonempty I]
    {l e c : ℝ} {k : ℕ}

def Arc (F : Type) [Field F] (c : ℝ) :=
  ∀ χ : CharF F, χ ≠ 0 → 256*c ≤ loss χ 1

theorem mild {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1) :
    exp (-x) ≤ 1-x/2 := by
  rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp x) (show 0 ≤ 1-x/2 by linarith))
  nlinarith

omit [Fintype I] [Nonempty I] in
theorem atten_small [Module F G] (v : I → G) (s : Finset I) (χ : CharF G)
    (gap : Arc F c) (he : 0 < e) (u : e ≤ 1/2) (p : 0 < l)
    (d : 2*l*s.card ≤ 1) :
    atten l e v s χ ≤ 1 - 64*c*l*(∑ i ∈ s, ind (χ (v i) ≠ 1)) := by
  have z (i : I) : 256*c*ind (χ (v i) ≠ 1) ≤ loss χ (v i) := by
    by_cases h : χ (v i) ≠ 1
    · rw [yes h,mul_one]
      have a : pull χ (v i) (1:F) = χ (v i) := by change χ ((1:F) • v i) = _;rw [one_smul]
      have b : (pull χ (v i) : CharF F) ≠ 0 := by
        intro t
        rw [t,AddChar.zero_apply] at a
        exact h a.symm
      simpa only [loss,a] using gap _ b
    rw [no h,mul_zero]
    exact loss_nn _ _
  have h := sum_le_sum (s:=s) fun i _ => z i
  rw [← mul_sum] at h
  have a := sum_le_sum (s:=s) fun i _ => loss_le χ (v i)
  rw [sum_const,nsmul_eq_mul] at a
  have m := sum_nonneg (s:=s) fun i _ => loss_nn χ (v i)
  have r := mul_nonneg p.le m
  have w := mul_le_mul_of_nonneg_left a p.le
  rw [atten,neg_mul]
  apply (mild (mul_nonneg (mul_nonneg p.le (by linarith)) m) _).trans
  · linarith only [mul_le_mul_of_nonneg_left h p.le,mul_le_mul_of_nonneg_left u r]
  linarith only [d,w,mul_nonneg he.le r]

theorem small_mean [Module F G] (v : I → G) (s : Finset I) (g : Arc F c)
    (he : 0 < e) (u : e ≤ 1/2) (p : 0 < l) (pc : 0 < c)
    (d : 2*l*s.card ≤ 1) (hk : 1 ≤ k)
    (gain : k * (size G * hits v) ≤ 32 * ∑ i ∈ s, hitCost v i) :
    avg (fourier G) (mainTerm l e v s) ≤ (1-c*l*(k+1:ℝ)) * coll (flat I) v := by
  let r := fun χ : CharF G => ∑ i ∈ s, ind (χ (v i) ≠ 1)
  have a (χ : CharF G) : mainTerm l e v s χ ≤
      (amp v χ - (64*c*l)*(amp v χ * r χ)) / size I^2 := by
    have b := power_nn (flat I) v χ
    have w := mul_le_mul_of_nonneg_left (power_le (flat I) v χ) b
    rw [mul_one,← pow_two] at w
    refine (mul_le_mul w (atten_small v s χ g he u p d) (exp_pos _).le b).trans ?_
    rw [flat_power]
    exact le_of_eq (by unfold r; ring)
  have t : ∑ χ, amp v χ * r χ = ∑ i ∈ s, hitCost v i := by
    simp only [r,mul_sum,hitCost]
    exact sum_comm
  refine (avg_le (fourier G) a).trans ?_
  rw [fourier_sum,← sum_div,sum_sub_distrib,← mul_sum,amp_sum,t,flat_coll,div_right_comm,
    ← mul_div_assoc,div_le_div_iff_of_pos_right (sq_pos_of_pos (size_pos I)),
    div_le_iff₀ (size_pos G)]
  have vpos := (size_pos I).trans_le (hits_floor v)
  have gpos := size_pos G
  have b : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  linarith only [mul_le_mul_of_nonneg_left gain (show 0 ≤ c*l by positivity),
    mul_le_mul_of_nonneg_right b (show 0 ≤ c*l*size G*hits v by positivity)]

variable [Fintype F] {n m : ℕ} [NeZero n]

theorem small_rect (odd : (2:F) ≠ 0) {A : Arr F n m} (h : ¬Bad A) (d : m+(k+1)=n)
    (g : Arc F c) (he : 0 < e) (u : e ≤ 1/2) (p : 0 < l) (pc : 0 < c)
    (r : 2*l*(k+1:ℝ) ≤ 1) (hk : 1 ≤ k) :
    ∃ s : Finset (Fin n), avg (fourier _) (mainTerm l e (feat A) s) ≤
      (1-c*l*(k+1:ℝ)) * coll (flat _) (feat A) := by
  obtain ⟨s,a,b⟩ := pivot_gain odd h d
  exact ⟨s,small_mean _ s g he u p pc (by simpa [a] using r) hk b⟩
