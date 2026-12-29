module
public import P.Exposure

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real Data
open scoped Classical
variable {n m k : ℕ} {F : Type} [Field F] [Fintype F]
  {p a : ℝ} {w : Fin (n+2) → ℝ} {d : Fin (n+2) → Dist (Cell F)}

def matchScore (k : ℕ) (i j : Fin n) (A : Arr (Cell F) n m) :=
  ind (cover A) * (ind (feat (value A) i = feat (value A) j) - rho F k)

omit [Field F] in
theorem solo_avg (d : Fin (n+1) → Dist (Cell F)) (m : ℕ) (i : Fin (n+1)) :
    avg (table d m) (fun A => ind (empty (tr A i))) = solo (d i) m := by
  simpa using alone_avg i d (m:=m) (fun _ => 1)

omit [Fintype F] in
theorem full_back (e : Perm (Fin (n+2))) {A : Arr (Cell F) (n+2) m}
    (h : full (fuse e A)) (u : ¬ empty (tr A (e 0)))
    (v : ¬ empty (tr A (e (Fin.succ 0)))) : full A := by
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  cases i using Fin.cases with
  | zero => exact u
  | succ i =>
    cases i using Fin.cases with
    | zero => exact v
    | succ i => exact h i.succ

theorem match_point (e : Perm (Fin (n+2))) (A : Arr (Cell F) (n+2) m)
    (k : ℕ) (u : a ≤ 1) :
    matchScore k (e (Fin.succ 0)) (e 0) A - a*ind (full A) ≤
    score k 0 (fuse e A) - a*ind (full (fuse e A)) +
      2*(ind (empty (tr A (e 0)))+ind (empty (tr A (e (Fin.succ 0)))) ) := by
  have non := add_nonneg (ind_nonneg (empty (tr A (e 0))))
    (ind_nonneg (empty (tr A (e (Fin.succ 0)))))
  by_cases b : full A
  · have g : ind (feat (value A) (e (Fin.succ 0)) = feat (value A) (e 0)) ≤
        ind (target (value (fuse e A)) 0) := by
      rw [value_fuse]
      apply ind_mono
      intro t
      have y : Agree (value A) ⊥ (e (Fin.succ 0)) (e 0) := by
        intro r
        rw [t,sub_self]
        exact zero_mem _
      exact fun r hr => merge_mem _ e y r hr
    rw [matchScore,score,cover,cover,live_fuse,yes b,yes (full_fuse e b),
      and_iff_left b,and_iff_left (full_fuse e b)]
    linarith only [non,mul_le_mul_of_nonneg_left g (ind_nonneg (live A))]
  have v : matchScore k (e (Fin.succ 0)) (e 0) A = 0 := by simp [matchScore,cover,b,ind]
  rw [v,no b,mul_zero,sub_zero]
  have j := (abs_le.mp (score_le (fuse e A) k 0)).1
  have t := mul_le_of_le_one_left (ind_nonneg (full (fuse e A))) u
  by_cases f : full (fuse e A)
  · rw [yes f] at j t ⊢
    have g : empty (tr A (e 0)) ∨ empty (tr A (e (Fin.succ 0))) :=
      or_iff_not_imp_left.mpr fun i => Classical.byContradiction fun o => b (full_back e f i o)
    rcases g with g|g
    · linarith only [j,t,yes f,yes g,ind_nonneg (empty (tr A (e (Fin.succ 0))))]
    linarith only [j,t,yes f,yes g,ind_nonneg (empty (tr A (e 0)))]
  rw [no f] at j ⊢
  linarith
