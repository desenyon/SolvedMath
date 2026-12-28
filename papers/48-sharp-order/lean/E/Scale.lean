module
public import E.TailStep

@[expose] public section
noncomputable section
namespace Expo
open Finset Filter Equiv
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {m n d : ℕ}

def Nbeta (F : Type) [Field F] [Fintype F] (n m : ℕ) := size F^n * beta F n m

theorem Nbeta_nonneg (F : Type) [Field F] [Fintype F] (n m : ℕ) :
    0 ≤ Nbeta F n m := mul_nonneg (pow_nonneg (size_pos F).le _) (beta_nonneg F n m)

theorem crude (F : Type) [Field F] [Fintype F] (n m : ℕ) (h : m≤n) :
    Nbeta F n m ≤ (m:ℝ)*size F^m := by
  have p := size_pos F
  induction m with
  | zero =>
    unfold Nbeta beta
    simp only [no (bad_empty _),av_const,mul_zero,Nat.cast_zero,zero_mul,le_refl]
  | succ m ih =>
    have g : beta F n (m+1) ≤ beta F n m + 1/size F^(n-m) := by
      rw [beta,av_cons,av_swap,beta,← av_const (X:=Arr F n m) (1/size F^(n-m)),← av_add]
      apply av_le
      intro A
      by_cases e : Bad A
      · rw [yes e]
        apply (av_bound fun _ => ind_le_one _).trans
        exact le_add_of_nonneg_right (by positivity)
      rw [no e,zero_add]
      exact extend_bound (by omega) e
    apply (mul_le_mul_of_nonneg_left g (pow_nonneg p.le n)).trans
    rw [mul_add,show size F ^ n * (1/size F^(n-m)) = size F^m by
      conv => lhs; lhs; rw [show n=m+(n-m) by omega,pow_add]
      field_simp]
    apply le_trans (add_le_add (ih (by omega)) (le_refl _))
    rw [Nat.cast_succ,← one_mul (size F ^ m)]
    calc
      _ = ((m:ℝ)+1)*size F^m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀
        (by linarith [size_ge F]) (by omega)) (by positivity)

theorem scale_start (odd : (2:F) ≠ 0) :
    ∃ c : ℝ, 0<c ∧ c<1 ∧ ∀ᶠ n : ℕ in atTop,
    Nbeta F (n+4) (n+3) ≤
    (1-c)*Nbeta F (n+3) (n+2) + (size F+1)*Nbeta F (n+3) (n+1) +
      size F*Nbeta F (n+2) n + size F*(n+6:ℝ) := by
  obtain ⟨c,u,v,l⟩ := start_strict odd
  refine ⟨c,u,v,?_⟩
  filter_upwards [l] with n h
  have p := size_pos F
  unfold Nbeta
  rw [pow_succ (size F) (n+3),mul_assoc]
  apply (mul_le_mul_of_nonneg_left h (pow_nonneg p.le _)).trans
  rw [pow_succ (size F) (n+2)]
  apply le_of_eq
  field_simp

theorem cap_strict {q : ℝ} (h : 3 ≤ q) (hd : 3 ≤ d) :
    q * cap q d ≤ 7/9 := by
  have p : 0<q := by linarith
  induction d,hd using Nat.le_induction with
  | base =>
    unfold cap
    push_cast
    field_simp
    nlinarith
  | succ d _ ih =>
    apply le_trans _ ih
    unfold cap
    rw [pow_succ,Nat.cast_succ]
    field_simp
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (sq_nonneg (q-1))]

theorem scale_mid (odd : (2:F) ≠ 0) (e : m+d=n) (hd : 3≤d) :
    Nbeta F (n+1) (m+2) ≤ size F*Nbeta F n m + 7/9*Nbeta F n (m+1) +
      size F * (Nbeta F n (m+2)/((m:ℝ)+2)) := by
  have p := size_pos F
  rw [Nbeta,pow_succ]
  apply (mul_le_mul_of_nonneg_left (simple_rec odd e) (by positivity)).trans
  have g := mul_le_mul_of_nonneg_right (cap_strict (size_three odd) hd) (Nbeta_nonneg F n (m+1))
  unfold Nbeta at *
  simp only [div_eq_mul_inv] at g ⊢
  linarith only [g]

def bulk (q : ℝ) := 4/5 + 144*q^2
def cutoff (q δ : ℝ) (d : ℕ) := q^3*(1/δ)*(2/q^(d-2))

theorem scale_tail (odd : (2:F) ≠ 0) (e : m+d=n+1) (hd : 3≤d)
    {δ : ℝ} (s : SmallWeight F δ)
    (z : av (fun u => charge F (n+1) u δ) ≤ 2/size F^(n+1)) :
    Nbeta F (n+3) (m+2) ≤
      ((m:ℝ)+2) * (2*size F^2) +
      cutoff (size F) δ d * Nbeta F n (m+1) +
      4/5 * Nbeta F (n+1) m +
      bulk (size F) *
        (cap (size F) d * Nbeta F (n+1) (m+1) + Nbeta F (n+1) (m+2)/((m:ℝ)+2)) := by
  have p := size_pos F
  apply (mul_le_mul_of_nonneg_left (tail_step odd e hd s z) (pow_nonneg p.le _)).trans
  have a := s.1
  apply le_of_eq
  unfold cutoff topFactor bulk Nbeta
  rw [pow_add (size F) n 3,pow_succ (size F) n]
  field_simp
