module
public import E.Induct

@[expose] public section
noncomputable section
namespace Expo
open Finset Filter Equiv
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {m n : ℕ}

theorem zero_column (F : Type) [Field F] [Fintype F] (n m : ℕ) :
    1 / size F ^ n ≤ beta F n (m+1) := by
  have y : size (V F n) = size F ^ n := by
    rw [size,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow];rfl
  rw [← y,← av_one (0 : V F n),beta,av_cons]
  apply av_le
  intro x
  rw [← av_const (X:=Arr F n m) (ind _)]
  apply av_le
  intro A
  apply ind_mono
  intro h r _
  rw [h,expand]
  simp

def law (n : ℕ) (a : F) : ℝ := av (fun A : Arr F n n => ind (pm A = a))

theorem law_score (a : F) (n : ℕ) :
    (size F * law (n+1) a - 1)/(size F-1) =
    beta F (n+1) n * score (-a) := by
  rw [law]
  have g : (fun A : Arr F (n+1) (n+1) => ind (pm A = a)) =
      (fun A => ind (-a + pm A = 0)) := by
    funext A
    rw [neg_add_eq_zero]
    exact congrArg ind (propext eq_comm)
  rw [g,← score_avg,av_cons,av_swap,beta,← av_rmul]
  apply av_eq
  intro A
  rw [score_linear _ (linear_pm A),fill]

theorem law_exact (a : F) (hn : 1≤n) :
    law n a - 1 / size F = beta F n (n-1) * (ind (a=0) - 1/size F) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have u := law_score a m
  rw [score,neg_eq_zero] at u
  have p := size_pos F
  have g : 0 < size F-1 := by linarith [size_ge F]
  field_simp at u
  rw [Nat.succ_sub_one]
  field_simp
  linarith

theorem gap_bound (a : F) (hn : 2≤n) :
    (1/size F) * (1/size F)^n ≤ |law n a - 1/size F| ∧
    |law n a - 1/size F| ≤ beta F n (n-1) := by
  rw [law_exact _ (by omega),abs_mul,abs_of_nonneg (beta_nonneg _ _ _)]
  have p := size_pos F
  have g : 0 ≤ 1/size F := by positivity
  have r : 2*(1/size F) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ p]
    linarith [size_ge F]
  have z : 1/size F ≤ |ind (a=0)-1/size F| ∧ |ind (a=0)-1/size F| ≤ 1 := by
    by_cases h : a=0
    · rw [yes h,abs_of_nonneg (by linarith : 0≤1-1/size F)]
      constructor <;> linarith
    rw [no h,zero_sub,abs_neg,abs_of_nonneg g]
    constructor <;> linarith
  constructor
  · rw [mul_comm,div_pow,one_pow]
    have a := zero_column F n (n-2)
    rw [show n-2+1=n-1 by omega] at a
    exact mul_le_mul a z.1 g (beta_nonneg _ _ _)
  exact mul_le_of_le_one_right (beta_nonneg _ _ _) z.2

theorem law_count (n : ℕ) (a : F) :
    law n a =
      ((univ.filter (fun X : Matrix (Fin n) (Fin n) F => X.permanent = a)).card:ℝ) /
        (size F)^(n^2) := by
  let f (X : Matrix (Fin n) (Fin n) F) := X.permanent = a
  have w : size (Matrix (Fin n) (Fin n) F) = size F ^ (n^2) := by
    rw [size,← Fintype.card_congr Matrix.of,Fintype.card_fun,Fintype.card_fun,
      Fintype.card_fin,Nat.cast_pow,Nat.cast_pow,← pow_mul,sq]
    rfl
  rw [← w,← av_count f,av_via Matrix.of]
  rfl
