module
public import E.Upper

@[expose] public section
noncomputable section
namespace Expo
open Finset
open scoped Classical
variable (F : Type) [Field F] [Fintype F]

theorem zeros_step (n m : ℕ) :
    1 + (size F ^ n-1)*beta F n m ≤ Nbeta F n (m+1) := by
  have p := size_pos F
  have h : beta F n m + 1/size F^n*(1-beta F n m) ≤ beta F n (m+1) := by
    rw [← vec_size,← av_one (0 : V F n),← av_rmul]
    conv => lhs; lhs; rw [← av_const (X:=V F n) (beta F n m)]
    rw [← av_add]
    conv => rhs; rw [beta,av_cons]
    apply av_le
    intro x
    by_cases hx : x=0
    · rw [yes hx,one_mul,add_sub_cancel]
      apply le_trans (av_const (X:=Arr F n m) 1).symm.le
      apply av_le
      intro A
      have b : Bad (add x A) := by
        intro r _
        rw [hx,expand]
        simp
      rw [yes b]
    rw [no hx,zero_mul,_root_.add_zero]
    exact av_le fun A => ind_mono fun b => b.cons x
  apply le_trans _ (mul_le_mul_of_nonneg_left h (pow_nonneg p.le n))
  apply le_of_eq
  field_simp
  ring

theorem zeros_lower (n m : ℕ) :
    (m:ℝ) ≤ (size F^n+m)*beta F n m := by
  induction m with
  | zero =>
    simpa only [Nbeta,Nat.cast_zero,_root_.add_zero] using Nbeta_nonneg F n 0
  | succ m ih =>
    have h := zeros_step F n m
    unfold Nbeta at h
    rw [Nat.cast_succ]
    linarith only [h,ih,mul_le_mul_of_nonneg_left (beta_step F n m)
      (show 0≤(m:ℝ)+1 by positivity)]

theorem uniform_lower (n m : ℕ) (h : m≤n) :
    (m:ℝ)/2 ≤ Nbeta F n m := by
  have p : (m:ℝ) ≤ size F^n := by
    have a : m ≤ 2^n := h.trans (Nat.lt_two_pow_self (n:=n)).le
    exact le_trans (by exact_mod_cast a : (m:ℝ) ≤ 2^n) (pow_le_pow_left₀ (by norm_num) (size_ge F) n)
  unfold Nbeta
  linarith only [zeros_lower F n m,mul_le_mul_of_nonneg_right p (beta_nonneg F n m)]
