module
public import E.Induct

@[expose] public section
noncomputable section
namespace Expo
open Finset Filter Equiv
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {m n : ℕ}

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
