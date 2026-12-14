import Frontiers.Pin

noncomputable section
namespace Ice
open Finset Real Matrix Filter Topology
variable {V : Type} [Fintype V]
lemma pivot (d p : ℝ) (hd : 1 ≤ d) (hp : 0 < p) (pl : p ≤ d+1/d) :
    1/(1+p) ≤ 1/d + log ((d+1/d)/p) := by
  have a : 0 < d := by linarith
  have b : 0 < d+1/d := by positivity
  have l := one_sub_inv_le_log_of_pos (div_pos b hp)
  rw [inv_div] at l
  have t : 1/(1+p) - 1/(d+1/d) ≤ 1 - p/(d+1/d) := by
    generalize d+1/d = t at b pl ⊢
    calc
      _ = (t-(1+p))/((1+p)*t) := by field_simp
      _ ≤ (t-p)/t := by
        rw [div_le_div_iff₀ (by positivity) b]
        nlinarith [mul_nonneg (show 0 ≤ p*t by positivity) (sub_nonneg.mpr pl)]
      _ = _ := by rw [sub_div,div_self b.ne']
  linarith [one_div_le_one_div_of_le a (show d ≤ d+1/d by simp;positivity)]

lemma harmonic (d : V → ℝ) (hd : ∀ i, 1 ≤ d i) (h : ℝ) (hp : 0 < h)
    (hm : ∑ i, 1 / d i = Fintype.card V / h) :
    (∑ i, w (d i) / d i) ≤ (Fintype.card V : ℝ) * w h / h := by
  have key (i : V) : w (d i) / d i ≤ (1 / d i) * log h + 1 / h := by
    have a : 0 < d i := by linarith [hd i]
    have t := log_le_sub_one_of_pos (div_pos a hp)
    rw [log_div a.ne' hp.ne'] at t
    refine (div_le_div_of_nonneg_right (show w (d i) ≤ log h + (d i)/h by unfold w;linarith) a.le).trans_eq ?_
    rw [add_div,div_right_comm (d i), div_self a.ne']; ring
  refine (sum_le_sum (s:=univ) fun i _ => key i).trans_eq ?_
  rw [sum_add_distrib,← sum_mul,hm,sum_const,card_univ,nsmul_eq_mul]
  unfold w; ring

variable [DecidableEq V]
theorem pivotSum (A : Matrix V V ℝ) (d p : V → ℝ)
    (hd : ∀ i, 1 ≤ d i) (ha : ∀ i j, A i j = A j i)
    (binary : ∀ i j, A i j = 0 ∨ A i j = 1) (row : ∀ i, ∑ j, A i j ≤ d i)
    (loopless : ∀ i, A i i = 0) (hp : ∀ i, 0 < p i)
    (pl : ∀ i, p i ≤ d i+1/d i)
    (factor : ∏ i, (p i/(d i+1/d i)) = (1 - normAdj A d).det)
    (C : ℝ) (hc : 0 ≤ C) :
    (∑ i, (1/d i + C/(1+p i) + C*log (d i/p i))) ≤
      (1+5*C) * ∑ i, w (d i) / d i := by
  let t i := d i+1/d i
  have dp (i) : 0 < d i := by linarith [hd i]
  have tp (i) : 0 < t i := by unfold t; have := dp i;positivity
  have e : ∑ i, log (t i / p i) ≤ 2 * ∑ i, w (d i) / d i := by
    have z := (pinned A d hd ha binary row loopless).2
    rw [← factor,Real.log_prod _ _ (fun i _ => (div_pos (hp i) (tp i)).ne'),← sum_neg_distrib] at z
    simp only [← Real.log_inv,inv_div] at z
    exact z
  have key (i) : 1/d i + C/(1+p i) + C*log (d i/p i) ≤
      (1+C)*(w (d i)/d i) + 2*C*log (t i/p i) := by
    have l := Real.log_le_log (div_pos (dp i) (hp i)) (div_le_div_of_nonneg_right
      (show d i ≤ t i from le_add_of_nonneg_right (by have := dp i; positivity)) (hp i).le)
    have a := div_le_div_of_nonneg_right (wge (hd i)) (dp i).le
    have b : 1/(1+p i) ≤ 1/d i + log (t i/p i) := pivot _ _ (hd i) (hp i) (pl i)
    rw [show C/(1+p i) = C*(1/(1+p i)) by ring]
    nlinarith [mul_le_mul_of_nonneg_left b hc,mul_le_mul_of_nonneg_left l hc,
      mul_le_mul_of_nonneg_left a hc]
  refine (sum_le_sum (s:=univ) fun i _ => key i).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith [mul_le_mul_of_nonneg_left e hc]

theorem convergence (h x : ℕ → ℝ) (C : ℝ) (growth : Tendsto h atTop atTop)
    (lo : ∀ i, 0 ≤ x i) (hi : ∀ i, x i ≤ C * (w (h i) / h i)) :
    Tendsto x atTop (𝓝 0) := by
  have t : Tendsto (fun z : ℝ => w z / z) atTop (𝓝 0) := by
    have a := Real.tendsto_pow_log_div_mul_add_atTop 1 0 0 one_ne_zero
    have b := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa only [w,add_div,one_mul,add_zero,pow_zero,pow_one] using a.add b
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (t.comp growth).const_mul C) lo hi

/-- The logarithmic loss can absorb the one-site remainder after division
by the weight of the degree. -/
lemma finePivot (d p : ℝ) (hd : 1 ≤ d) (hp : 0 < p) (pl : p ≤ d+1/d) :
    1/(1+p) ≤ 1/d + (1/w d)*log ((d+1/d)/p) := by
  let t := d + 1/d
  have a : 0 < d := by linarith
  have b : 0 < t := by unfold t; positivity
  have c : d ≤ t := le_add_of_nonneg_right (by positivity)
  have wp : 0 < w d := by linarith [wge hd]
  have k : 0 ≤ 1-p/t := sub_nonneg.mpr ((div_le_one b).mpr pl)
  have l := one_sub_inv_le_log_of_pos (div_pos b hp)
  rw [inv_div] at l
  have m : w d ≤ p+log (t/p) := by
    unfold w
    rw [log_div b.ne' hp.ne']
    linarith [log_le_log a c,log_le_sub_one_of_pos hp]
  have u : (1-p/t)/(1+p) ≤ 1/w d * log (t/p) := by
    rw [one_div (w d), inv_mul_eq_div, div_le_div_iff₀ (by positivity) wp]
    nlinarith [mul_le_mul_of_nonneg_left m k, mul_le_mul_of_nonneg_left l hp.le,
      mul_nonneg (div_pos hp b).le (k.trans l)]
  calc
    _ ≤ 1/t + (1-p/t)/(1+p) := by
      have H : 1/t + (1-p/t)/(1+p) = 1/(1+p)+1/t/(1+p) := by field_simp; ring
      rw [H]
      exact le_add_of_nonneg_right (by positivity)
    _ ≤ _ := add_le_add (one_div_le_one_div_of_le a c) u

lemma descendingSum (a f : ℕ → ℝ) (ha : ∀ i, a (i+1) ≤ a i) (n : ℕ)
    (pref : ∀ m ≤ n, 0 ≤ ∑ i ∈ range m, f i) :
    a n * (∑ i ∈ range n, f i) ≤ ∑ i ∈ range n, a i * f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have m := ih (fun i h => pref i (Nat.le_succ_of_le h))
    refine (mul_le_mul_of_nonneg_right (ha n) (pref (n+1) le_rfl)).trans ?_
    rw [sum_range_succ,sum_range_succ,mul_add]
    exact add_le_add m le_rfl
/-- The determinant bound on every initial principal submatrix supplies
the prefix hypothesis when degrees are in nondecreasing order. -/
theorem remainders (d p : ℕ → ℝ) (n : ℕ) (hd : ∀ i, 1 ≤ d i)
    (sorted : ∀ i, d i ≤ d (i+1)) (hp : ∀ i < n, 0 < p i)
    (pl : ∀ i < n, p i ≤ d i+1/d i)
    (pref : ∀ m ≤ n, (∑ i ∈ range m, log ((d i+1/d i)/p i)) ≤
      2 * ∑ i ∈ range m, w (d i)/d i) :
    (∑ i ∈ range n, 1/(1+p i)) ≤ 3 * ∑ i ∈ range n, 1/d i := by
  let a (i : ℕ) := 1/w (d i)
  let f (i : ℕ) := 2*(w (d i)/d i)-log ((d i+1/d i)/p i)
  have wp (i) : 0 < w (d i) := by linarith [wge (hd i)]
  have ha (i) : a (i+1) ≤ a i := by
    apply one_div_le_one_div_of_le (wp i)
    unfold w
    exact add_le_add (le_refl _) (log_le_log (by linarith [hd i]) (sorted i))
  have pf (m) (h : m ≤ n) : 0 ≤ ∑ i ∈ range m, f i := by
    simp only [f,sum_sub_distrib,← mul_sum]
    exact sub_nonneg.mpr (pref m h)
  have z := (mul_nonneg (show 0 ≤ a n from one_div_nonneg.mpr (wp n).le)
    (pf n le_rfl)).trans (descendingSum a f ha n pf)
  have e (i) (hi : i ∈ range n) : 1/(1+p i) + a i*f i ≤ 3*(1/d i) := by
    have h := mem_range.mp hi
    have u := finePivot (d i) (p i) (hd i) (hp i h) (pl i h)
    have b : 1/w (d i)*(2*(w (d i)/d i)) = 2*(1/d i) := by
      have := wp i
      field_simp
    unfold a f
    linarith
  have t := sum_le_sum (s:=range n) e
  rw [sum_add_distrib,← mul_sum] at t
  linarith

/-- The integral losses leave the leading coefficient r intact. -/
theorem sharpLoss (d p : ℕ → ℝ) (n : ℕ) (hd : ∀ i, 1 ≤ d i)
    (sorted : ∀ i, d i ≤ d (i+1)) (hp : ∀ i < n, 0 < p i)
    (pl : ∀ i < n, p i ≤ d i+1/d i)
    (pref : ∀ m ≤ n, (∑ i ∈ range m, log ((d i+1/d i)/p i)) ≤
      2 * ∑ i ∈ range m, w (d i)/d i)
    (r B K : ℝ) (hr : 0 ≤ r) (hb : 0 ≤ B) :
    (∑ i ∈ range n, (K/d i + r/2 * log (d i/p i) + B/(1+p i))) ≤
    ∑ i ∈ range n, (r*log (d i)+(r+K+3*B))/d i := by
  have u := remainders d p n hd sorted hp pl pref
  have z : (∑ i ∈ range n, log (d i/p i)) ≤ 2 * ∑ i ∈ range n, w (d i)/d i := by
    refine le_trans (sum_le_sum ?_) (pref n le_rfl)
    intro i hi
    have a : 0 < d i := by linarith [hd i]
    have h := hp i (mem_range.mp hi)
    exact log_le_log (div_pos a h) (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) h.le)
  calc
    _ = K*(∑ i ∈ range n, 1/d i) + r/2*(∑ i ∈ range n, log (d i/p i)) +
        B*(∑ i ∈ range n, 1/(1+p i)) := by
      simp only [mul_sum,← sum_add_distrib]
      apply sum_congr rfl;intros;ring
    _ ≤ K*(∑ i ∈ range n, 1/d i) + r/2*(2*∑ i ∈ range n, w (d i)/d i) +
        B*(3*∑ i ∈ range n, 1/d i) :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left z (by positivity)))
        (mul_le_mul_of_nonneg_left u hb)
    _ = _ := by
      simp only [mul_sum,← sum_add_distrib]
      apply sum_congr rfl;intros;unfold w;ring
end Ice
