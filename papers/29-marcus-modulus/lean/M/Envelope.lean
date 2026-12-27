module
public import M.Small
public import M.Upper

@[expose] public section
noncomputable section
namespace Modulus
open Real

theorem xl_chord {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1) :
    xl (a*x+b*y) ≤ a*xl x + b*xl y := convexOn_mul_log.2 hx hy ha hb hs

theorem xl_two {x p m : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hu : p ≤ m) :
    xl (x+p) + xl (x+(m-p)) ≤ xl x + xl (x+m) := by
  rcases (hp.trans hu).eq_or_lt with h|h
  · have e := le_antisymm (hu.trans h.ge) hp
    rw [←h,e]; simp
  let a := p/m
  have ha : 0 ≤ a := div_nonneg hp h.le
  have hb : 0 ≤ 1-a := sub_nonneg.mpr ((div_le_one h).mpr hu)
  have he : a*m = p := div_mul_cancel₀ _ h.ne'
  have he1 : x+p = (1-a)*x+a*(x+m) := by linarith
  have he2 : x+(m-p) = a*x+(1-a)*(x+m) := by linarith
  rw [he1,he2]
  have hm := add_nonneg hx h.le
  linarith [xl_chord hx hm hb ha (by ring),xl_chord hx hm ha hb (by ring)]

theorem half_bound {m p : ℝ} (hp : 0 ≤ p) (hu : p ≤ m) (hm : m ≤ 1) :
    bound3 m p ≤ entropy2 m / 2 := by
  have h := xl_two (x:=0) le_rfl hp hu
  have h' := xl_two (x:=1-m) (by linarith) hp hu
  have h0 : xl 0 = 0 := by simp [xl]
  have h1 : xl 1 = 0 := by simp [xl]
  simp only [zero_add,h0] at h
  rw [sub_add_cancel,h1] at h'
  unfold bound3 entropy2 tri
  rw [add_sub_cancel]
  linarith

def entropyLine (q m : ℝ) := -m * log q - (1-m)*log (1-q)

theorem upper_line {m q : ℝ} (hm : 0 ≤ m) (hu : m ≤ 1) (hq : 0 < q) (hq' : q < 1) :
    entropy2 m ≤ entropyLine q m := by
  have h := log_score hm hq.le (fun _ => hq)
  have e := log_score (sub_nonneg.mpr hu) (sub_pos.mpr hq').le (fun _ => sub_pos.mpr hq')
  unfold entropy2 entropyLine xl
  linarith

theorem half_log {m r : ℝ} (hm : 0 ≤ m) (hu : m ≤ 1) (hr : 0 < r) :
    m*log r + entropy2 m/2 ≤ log (1+r^2)/2 := by
  have h := upper_line hm hu (show 0 < r^2/(1+r^2) by positivity)
    ((div_lt_one (by positivity)).mpr (by linarith))
  unfold entropyLine at h
  rw [show 1-r^2/(1+r^2) = (1+r^2)⁻¹ by field_simp;ring,log_inv,
    log_div (by positivity) (by positivity),log_pow] at h
  norm_num at h
  linarith

theorem small_row {m r : ℝ} (hm : 0 ≤ m) (hu : m ≤ 9/1000) (hr : 1/10 ≤ r) :
    m*log r + entropy2 m/2 ≤ (9/1000)*log r + entropy2 (9/1000)/2 := by
  have h := upper_line hm (by linarith) (q:=9/1000) (by norm_num) (by norm_num)
  have hr' : 0 < r := by linarith
  have he : 9/1000 ≤ (1-9/1000)*r^2 := by nlinarith
  have hl := log_le_log (by norm_num) he
  rw [log_mul (by norm_num) (by positivity),log_pow] at hl
  push_cast at hl
  unfold entropyLine at h
  unfold entropy2 xl at h ⊢
  linarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu)]

end Modulus
