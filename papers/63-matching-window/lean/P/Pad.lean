module
public import P.Strip

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real Data
open scoped Classical
variable {n m : ℕ} {F : Type} [Field F] [Fintype F] {p : ℝ}

def pad {X : Type} (x : X) (d : Fin n → X) : (j : ℕ) → Fin (n+j) → X
  | 0 => d
  | j+1 => add x (pad x d j)

def singles (w : Fin n → ℝ) := ∑ i, ind (w i=1)

theorem singles_pos (w : Fin n → ℝ) : 0 ≤ singles w :=
  sum_nonneg fun _ _ => ind_nonneg _

theorem singles_max (w : Fin n → ℝ) : singles w ≤ size (Fin n) := by
  simpa [size,singles] using sum_le_sum (s:=univ) fun i => fun _ => ind_le_one (w i=1)

theorem singles_min {w : Fin n → ℝ} {d : Fin n → Dist (Cell F)}
    (h : ∀ i, Good p (w i) (d i)) :
    2*size (Fin n)-total w ≤ singles w := by
  have g (i : Fin n) : 2-w i ≤ ind (w i=1) := by
    rcases (h i).tag with t|t
    · rw [yes t,t];norm_num
    linarith only [t,ind_nonneg (w i=1)]
  simpa [size,total,singles,sum_sub_distrib,mul_comm] using sum_le_sum (s:=univ) fun i _ => g i

theorem pad_sum (w : Fin n → ℝ) (f : ℝ → ℝ) (j : ℕ) :
    ∑ i, f (pad 1 w j i) = (∑ i, f (w i)) + j*f 1 := by
  induction j with
  | zero => simp [pad]
  | succ j ih =>
    rw [pad]
    change (∑ i : Fin (n+j+1), f (add 1 (pad 1 w j) i)) = _
    rw [Fin.sum_univ_succ]
    simp only [add_zero,add_succ,ih,Nat.cast_succ]
    ring

@[simp] theorem pad_total (w : Fin n → ℝ) (j : ℕ) :
    total (pad 1 w j) = total w + j := by simpa [total] using pad_sum w id j

@[simp] theorem pad_sq (w : Fin n → ℝ) (j : ℕ) :
    sqWt (pad 1 w j) = sqWt w + j := by
  have h := pad_sum w (fun x => x^2) j
  norm_num at h
  exact h

@[simp] theorem pad_single (w : Fin n → ℝ) (j : ℕ) :
    singles (pad 1 w j) = singles w + j := by
  simpa [singles] using pad_sum w (fun x => ind (x=1)) j

theorem pad_good {w : Fin n → ℝ} {d : Fin n → Dist (Cell F)}
    (h : ∀ i, Good p (w i) (d i)) (a : 0 ≤ p) (b : p ≤ 1) (c : p ≤ 1/2) (j : ℕ) :
    ∀ i, Good p (pad 1 w j i) (pad (seed F a b) d j i) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro i
    cases i using Fin.cases with
    | zero => exact good_seed _ a b c
    | succ i => simpa only [pad,add_succ] using ih i

def slicePr (d : Fin n → Dist (Cell F)) (m j : ℕ) := pr (table d m) (category j)

theorem count_empty (d : Fin n → Dist (Cell F)) (m j : ℕ) :
    ∑ i, avg (table d m) (fun A => ind (empty (tr A i))*ind (category j A)) =
    (j:ℝ)*slicePr d m j := by
  rw [← avg_sum _ univ (fun A i => ind (empty (tr A i))*ind (category j A)),slicePr,pr,
    ← avg_mul]
  apply avg_eq
  intro A
  rw [← sum_mul]
  by_cases g : category j A
  · rw [← vacancies,g.2]
  rw [no g,mul_zero,mul_zero]
