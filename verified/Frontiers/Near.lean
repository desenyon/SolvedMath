import Frontiers.Tail
/-! The bounded deficit range and the explicit relative error. -/
noncomputable section
namespace Palette
open Ice Real Filter Topology
def margin (q S : ℝ) := (q-1)/2*S + (q-1)*(1+log q) + cq q
variable {q S : ℕ}

lemma margin_pos (hq : 2 ≤ (q:ℝ)) : 0 < margin q S := by
  have := cq_pos hq
  have h := log_nonneg (show 1 ≤ (q:ℝ) by linarith)
  have r : 0 < (q:ℝ)-1 := by linarith
  unfold margin;positivity

lemma small_site {k d s : ℝ} (hq : 2 ≤ (q:ℝ)) (hk : 0 < k) (hl : 1 ≤ log k)
    (hd : k ≤ d) (hs : 0 ≤ s) (hb : s ≤ S) (e : k*q = d+s) :
    siteLog q d ≤ baseLog q (k*q) + margin q S * (log k / k) := by
  have p : 0 < (q:ℝ) := by linarith
  have v : 0 < d := by linarith
  have r : 0 ≤ (q:ℝ)-1 := by linarith
  have b : log (k*q) - log d ≤ S/d := by
    rw [← log_div (by positivity) v.ne']
    apply (log_le_sub_one_of_pos (by positivity)).trans
    rw [sub_le_iff_le_add,← div_self v.ne']
    rw [← add_div];apply div_le_div_of_nonneg_right (by linarith) v.le
  have a : log d ≤ log k + log q := by
    rw [← log_mul hk.ne' p.ne'];exact log_le_log v (by linarith)
  have u : 0 ≤ (q:ℝ)-1 := by linarith
  have g : (q:ℝ)-1 + 0 ≤ margin q S := by
    have l := log_nonneg (show 1 ≤ (q:ℝ) by linarith)
    unfold margin
    nlinarith [mul_nonneg u (Nat.cast_nonneg (α:=ℝ) S),cq_pos hq]
  have z := mul_nonneg (by linarith : 0 ≤ margin q S - ((q:ℝ)-1))
    (by linarith : 0 ≤ log k-1)
  rw [← mul_div_assoc]
  apply le_trans (b:=baseLog q (k*q) + margin q S*log k/d)
  · unfold siteLog baseLog
    rw [← sub_le_iff_le_add',add_sub_right_comm,sub_sub_sub_cancel_left]
    have t := mul_le_mul_of_nonneg_left b (div_nonneg r (by norm_num : (0:ℝ) ≤ 2))
    rw [← mul_div_assoc] at t
    rw [show ((q:ℝ)-1)/2 * log (k*q) - ((q:ℝ)-1)/2 * log d =
      ((q:ℝ)-1)/2 * (log (k*q) - log d) by ring]
    apply (add_le_add t (le_refl _)).trans
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ v.le
    unfold margin at z ⊢
    nlinarith [mul_le_mul_of_nonneg_left a r]
  have f : 0 < margin q S := margin_pos hq
  have l : 0 < log k := by linarith
  exact add_le_add (le_refl _) (div_le_div_of_nonneg_left (mul_pos f l).le hk hd)

lemma small_deficit {k s d : ℕ} (hq : 2 ≤ q) (hk : 0 < (k:ℝ)) (hl : 1 ≤ log k)
    (hkS : S ≤ k) (hs : s ≤ S) (e : k*q = d+s) :
    localBound q (k*q) d ≤ scale q (k*q) * exp (margin q S * (log k / k)) := by
  have a : k*2 ≤ k*q := Nat.mul_le_mul_left k hq
  have b : k ≤ d := by omega
  have h := small_site (q:=q) (S:=S) (s:=s) (d:=d) (by exact_mod_cast hq) hk hl
    (by exact_mod_cast b) (by positivity) (by exact_mod_cast hs) (by exact_mod_cast e)
  rw [localBound,scale,show k*q-d=s by omega,mul_assoc,mul_assoc,mul_assoc,← exp_add,Nat.cast_mul]
  have := term_pos hq s
  exact mul_le_mul_of_nonneg_left (mul_le_mul (peak_max hq s)
    (exp_le_exp.mpr h) (exp_pos _).le (term_pos hq _).le) (by positivity)

lemma linear_exp {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) : exp x ≤ 1 + exp 1 * x := by
  have a := convexOn_exp.2 (Set.mem_univ (1:ℝ)) (Set.mem_univ (0:ℝ)) hx
    (sub_nonneg.mpr h) (by ring)
  simp only [smul_eq_mul,mul_one,mul_zero,add_zero,exp_zero] at a
  linarith

lemma log_decay (A : ℝ) : Tendsto (fun k : ℕ => A * (log k / k)) atTop (𝓝 0) := by
  have l : Tendsto (fun z : ℝ => log z / z) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simpa [Function.comp_def] using (l.comp tendsto_natCast_atTop_atTop).const_mul A
end Palette
