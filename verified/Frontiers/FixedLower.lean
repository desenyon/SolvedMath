import Frontiers.Factorial
import Frontiers.WordBound
/-! Lower bound at an arbitrary fixed deficit, followed by optimization. -/
noncomputable section
namespace Cube
open Real Palette Finset
open scoped Nat

lemma divide_bulk {q k s d : ℕ} (hk : 0 < k) (hq : 0 < q) (he : k*q = d+s)
    (w : ℝ) (b : ((q+s-1).choose s:ℝ) * (((k*q)!:ℝ) * ((k:ℝ)-s)^s) ≤
      w * (k !:ℝ)^q * ((k:ℝ)*q)^s) :
    term q s * center q k * (((k:ℝ)-s)/k)^s ≤ w / (√(q:ℝ))^d := by
  let r := √(q:ℝ)
  have p : 0 < r := by unfold r;positivity
  have t : r^(k*q) * r^s = r^d * (q:ℝ)^s := by
    rw [he,pow_add,mul_assoc,← pow_add,← two_mul, pow_mul]
    rw [show r^2 = (q:ℝ) by unfold r;rw [sq_sqrt (by positivity)]]
  rw [term,center,div_pow,div_mul_div_comm,div_mul_div_comm,
    div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_pow] at b
  calc
    _ ≤ (w * (k !:ℝ)^q * ((k:ℝ)^s * (q:ℝ)^s))* r^d := by
      unfold r;rw [mul_assoc ((_:ℕ):ℝ) ((k*q)!:ℝ)];exact mul_le_mul_of_nonneg_right b (by positivity)
    _ = w * (r^s * ((k !:ℝ)^q * r^(k*q)) * (k:ℝ)^s) := by
      linear_combination - w * (k !:ℝ)^q * (k:ℝ)^s * t

variable (C : Type) [Fintype C] [DecidableEq C] [Nonempty C]
theorem scaled_words {k s : ℕ} (hs : s ≤ k) (hk : 0 < k) :
    term (Fintype.card C) s * center (Fintype.card C) k * (((k:ℝ)-s)/k)^s ≤ B C k := by
  let q := Fintype.card C
  let d := k*q - s
  have p : 0 < q := Fintype.card_pos
  have z : k*q = d+s := (Nat.sub_add_cancel (hs.trans (Nat.le_mul_of_pos_right k p))).symm
  have a := bulk C hs z
  apply le_trans _ (common_lower C k d)
  apply divide_bulk hk p z
  rw [← Nat.cast_sub hs]
  exact_mod_cast a

lemma retained {k s : ℕ} (hk : 0 < k) (hs : 2*s ≤ k) :
    -2*(s:ℝ)^2/k ≤ log ((((k:ℝ)-s)/k)^s) := by
  have a : 2*(s:ℝ) ≤ k := by exact_mod_cast hs
  have p : 0 < (k:ℝ) := by positivity
  have u : 0 < (k:ℝ)-s := by linarith
  have v : -2*(s:ℝ)/k ≤ 1 - (((k:ℝ)-s)/k)⁻¹ := by
    rw [inv_div,le_sub_comm,div_le_iff₀ u]
    field_simp
    rw [le_div_iff₀ p]
    nlinarith [(show 0 ≤ (s:ℝ) by positivity)]
  rw [log_pow,show -2*(s:ℝ)^2/k = (s:ℝ)*(-2*s/k) by ring]
  exact mul_le_mul_of_nonneg_left (v.trans (one_sub_inv_le_log_of_pos (by positivity))) (by positivity)

def penalty (q : ℕ) := (q:ℝ) + 2*(peak q:ℝ)^2

theorem fixed_lower (hq : 2 ≤ Fintype.card C) {k : ℕ} (hk : 0 < k)
    (hs : 2*peak (Fintype.card C) ≤ k) :
    scale (Fintype.card C) (k * Fintype.card C) * (1-penalty (Fintype.card C)/k) ≤ B C k := by
  let q := Fintype.card C
  let s := peak q
  have qp : 0 < q := Fintype.card_pos
  have kp : 0 < (k:ℝ) := by positivity
  have sp : 0 < (k:ℝ)-s := by rw [sub_pos];exact_mod_cast (show s < k by unfold s q;omega)
  have a := term_pos hq (peak q)
  have z : 0 < scale q (k*q) := by unfold scale q;positivity
  have t : 1-penalty q/k ≤ exp (-(penalty q/k)) := by linarith [add_one_le_exp (-(penalty q/k))]
  refine (mul_le_mul_of_nonneg_left t z.le).trans (le_trans ?_ (scaled_words C (s:=s) (k:=k)
    (by unfold s q;omega) hk))
  have c := center_pos (k:=k) qp
  have r : 0 < term q s := a
  rw [← log_le_log_iff (mul_pos z (exp_pos _)) (mul_pos (mul_pos r c) (by positivity)),
    log_mul z.ne' (exp_pos _).ne',log_exp,log_mul (mul_pos r c).ne' (by positivity),
    log_mul r.ne' c.ne',center_log qp hk,scale,log_mul (by positivity) (by positivity),
    log_mul a.ne' (exp_pos _).ne',log_exp]
  have b := (stirling_error (Nat.mul_pos hk qp)).1
  have u := mul_le_mul_of_nonneg_left (stirling_error hk).2 (show 0 ≤ (q:ℝ) by positivity)
  have v := retained hk hs
  unfold penalty
  unfold s q at *
  simp only [div_eq_mul_inv] at u v ⊢
  linarith only [b,u,v]
end Cube
