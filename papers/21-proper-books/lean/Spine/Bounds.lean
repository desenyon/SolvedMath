module
public import Spine.Rate
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Spine
variable {d m : ℕ}

theorem up_step (d : ℕ) (hd : 0 < d) (c : ℚ) (hc : 0 ≤ c) :
    (1+c/d)^d ≤ (1+c/((d:ℚ)+1))^(d+1) := by
  let r : ℚ := 1+c/d
  let s : ℚ := 1+c/((d:ℚ)+1)
  let x : ℚ := -(c/(((d:ℚ)+1)*(d+c)))
  have he : r*(1+x)=s := by unfold r x s; field_simp; ring
  have hh : 1 ≤ (1+d*x)*s := by unfold x s; field_simp; nlinarith [sq_nonneg c]
  have hx : -2 ≤ x := by
    unfold x; field_simp
    have : (0:ℚ) ≤ d*c := by positivity
    nlinarith
  have h := mul_le_mul_of_nonneg_right (one_add_mul_le_pow hx d)
    (show 0 ≤ s*r^d by unfold s r; positivity)
  change r^d ≤ s^(d+1)
  calc
    _ ≤ (1+d*x)*(s*r^d) := by rw [← mul_assoc]; exact le_mul_of_one_le_left (by unfold r; positivity) hh
    _ ≤ _ := h
    _ = (r*(1+x))^d*s := by rw [mul_pow]; ring
    _ = _ := by rw [he,pow_succ]

theorem down_step (d : ℕ) (hd : 0 < d) :
    (1+1/((d:ℚ)+1))^(d+2) ≤ (1+1/(d:ℚ))^(d+1) := by
  let r : ℚ := 1+1/(d:ℚ)
  let s : ℚ := 1+1/((d:ℚ)+1)
  let x : ℚ := 1/((d:ℚ)*(d+2))
  have he : s*(1+x)=r := by unfold r x s; field_simp; ring
  have hh : s ≤ 1+((d:ℚ)+1)*x := by unfold x s; field_simp; nlinarith
  have g := one_add_mul_le_pow (show -2 ≤ x by unfold x; linarith [show (0:ℚ) ≤ 1/((d:ℚ)*(d+2)) by positivity]) (d+1)
  push_cast at g
  change s^(d+1+1) ≤ r^(d+1)
  rw [pow_succ,← he,mul_pow]
  exact mul_le_mul_of_nonneg_left (hh.trans g) (by unfold s; positivity)

theorem cube_ratio (hd : 6 ≤ d) : (d+1)^d ≤ 3*d^d := by
  have h : (1+1/(d:ℚ))^(d+1) ≤ 3 := by
    induction d,hd using Nat.le_induction with
    | base => norm_num
    | succ d hd ih => push_cast; exact (down_step d (by omega)).trans ih
  have he : (((d:ℚ)+1)/d)^d ≤ 3 := by
    rw [add_div,div_self (by positivity)]
    exact (pow_le_pow_right₀ (by simp : (1:ℚ) ≤ 1+1/d) (Nat.le_succ _)).trans h
  rw [div_pow,div_le_iff₀ (by positivity)] at he
  exact_mod_cast he

theorem ratio_aux (a b c : ℕ) (hm : 0 < m) (hd : m ≤ d)
    (hh : (a:ℚ) ≤ b*(1+(c:ℚ)/m)^m) : a*d^d ≤ b*(d+c)^d := by
  have h : (a:ℚ) ≤ b*(1+(c:ℚ)/d)^d := by
    induction d,hd using Nat.le_induction with
    | base => exact hh
    | succ d hd ih =>
      push_cast
      exact ih.trans (mul_le_mul_of_nonneg_left (up_step d (by omega) _ (by positivity)) (by positivity))
  have hp : 0 < d := by omega
  rw [show 1+(c:ℚ)/d = (↑d+c)/d by field_simp,div_pow,← mul_div_assoc,
    le_div_iff₀ (by positivity)] at h
  exact_mod_cast h

theorem ratio_left (hd : 6 ≤ d) : 5*d^d ≤ 2*(d+1)^d :=
  ratio_aux 5 2 1 (by decide : 0 < 6) hd (by norm_num)

theorem threshold_ratio (hd : 5 ≤ m) : 8*(threshold m + (m+1)^2) ≤ 9*m^m := by
  by_cases h : m=5
  · subst m; decide
  have e : 6 ≤ m := by omega
  have h0 : 2*(m-1)^(m-1) ≤ m^(m-1) := by
    have h' := ratio_aux 2 1 1 (d:=m-1) (by decide : 0 < 1) (by omega) (by norm_num)
    rwa [Nat.sub_add_cancel (by omega), one_mul] at h'
  have h1 : 8*(m+1)^2 ≤ m^(m-1) := by
    apply le_trans _ (Nat.pow_le_pow_right (show 0 < m by omega) (show 4 ≤ m-1 by omega))
    have : 8*(m+1)^2 ≤ (6*m)^2 := by nlinarith
    exact this.trans (by rw [show 4=2*2 by decide,pow_mul]; exact Nat.pow_le_pow_left (by nlinarith) _)
  have h2 := threshold_le (m-2)
  rw [show m-2+1=m-1 by omega] at h2
  have h3 : 6*(m-1)^(m-2) ≤ m^(m-1) := by
    calc
      _ ≤ m*m^(m-2) := Nat.mul_le_mul e (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by rw [← pow_succ',show m-2+1=m-1 by omega]
  have eq : threshold m = m^m+(m-1)^(m-1)+threshold (m-2) := by
    have hh : ∀ n : ℕ, 0 < n → threshold n = n^n+threshold (n-1) := by
      intro n hn; cases n with
      | zero => omega
      | succ n => rw [threshold,Nat.add_sub_cancel]
    rw [hh m (by omega),hh (m-1) (by omega),Nat.sub_sub,add_assoc]
  by_cases he : m=6
  · subst m; decide
  have h5 : 7*m^(m-1) ≤ m^m := by
    exact (Nat.mul_le_mul_right _ (by omega : 7 ≤ m)).trans_eq (by rw [← pow_succ',Nat.sub_add_cancel (by omega)])
  omega

theorem small_tail (hd : 6 ≤ d) :
    9*(threshold (d-1) + d^2) ≤ 2*(d+1)^(d-1) := by
  have h := threshold_ratio (m:=d-1) (by omega)
  have h' := ratio_aux 81 16 2 (d:=d-1) (by decide : 0 < 5) (by omega) (by norm_num)
  rw [Nat.sub_add_cancel (by omega)] at h
  rw [show d-1+2=d+1 by omega] at h'
  omega

theorem far_left (hd : 6 ≤ d) :
    2*(threshold d + d^2) ≤ d*(d+1)^(d-1) := by
  by_cases he : d=6
  · subst d; decide
  have h := small_tail hd
  have hr := ratio_left hd
  have eq : threshold d=d^d+threshold (d-1) := by
    cases d with
    | zero => omega
    | succ d => rw [threshold,Nat.add_sub_cancel]
  rw [show (d+1)^d = (d+1)*(d+1)^(d-1) by rw [← pow_succ',Nat.sub_add_cancel (by omega)],Nat.succ_mul d] at hr
  have := Nat.mul_le_mul_right ((d+1)^(d-1)) (show 7 ≤ d by omega)
  omega
