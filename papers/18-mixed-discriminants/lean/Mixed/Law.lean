module
public import Mixed.Factor
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section
noncomputable section
namespace Mixed
open Finset Polynomial

def avg (p : ℝ[X]) (f : ℕ → ℝ) : ℝ := p.sum fun k r => r * f k

theorem avg_add_poly (p q : ℝ[X]) (f : ℕ → ℝ) :
    avg (p+q) f = avg p f + avg q f :=
  Polynomial.sum_add_index _ _ _ (by simp) (by intros; simp [add_mul])

theorem avg_smul (c : ℝ) (p : ℝ[X]) (f : ℕ → ℝ) :
    avg (c • p) f = c * avg p f := by
  unfold avg
  rw [Polynomial.sum_smul_index _ _ _ (by simp)]
  simp [Polynomial.sum_def,Finset.mul_sum,mul_assoc]

theorem avg_C (c : ℝ) (p : ℝ[X]) (f : ℕ → ℝ) :
    avg (C c * p) f = c * avg p f := by
  induction p using Polynomial.induction_on' with
  | add p q ih jh => rw [mul_add,avg_add_poly,avg_add_poly,ih,jh,mul_add]
  | monomial k r => simp [C_mul_monomial,avg,Polynomial.sum_monomial_index,mul_assoc]

theorem avg_X (p : ℝ[X]) (f : ℕ → ℝ) :
    avg (X * p) f = avg p (fun k => f (k+1)) := by
  induction p using Polynomial.induction_on' with
  | add p q ih jh => rw [mul_add,avg_add_poly,avg_add_poly,ih,jh]
  | monomial k r =>
    have e : X * monomial k r = monomial (k+1) r := by
      rw [← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial,pow_succ]
      ring
    rw [e]
    simp [avg,Polynomial.sum_monomial_index]

theorem avg_one (f : ℕ → ℝ) : avg 1 f = f 0 := by
  rw [← monomial_zero_one]
  rw [avg,Polynomial.sum_monomial_index _ _ (by simp),one_mul]

theorem avg_add (p : ℝ[X]) (f h : ℕ → ℝ) :
    avg p (fun k => f k + h k) = avg p f + avg p h := by
  simp [avg,Polynomial.sum_def,mul_add,Finset.sum_add_distrib]

theorem avg_sub (p : ℝ[X]) (f h : ℕ → ℝ) :
    avg p (fun k => f k - h k) = avg p f - avg p h := by
  simp [avg,Polynomial.sum_def,mul_sub,Finset.sum_sub_distrib]

theorem avg_mul (p : ℝ[X]) (c : ℝ) (f : ℕ → ℝ) :
    avg p (fun k => c * f k) = c * avg p f := by
  simp only [avg,Polynomial.sum_def,Finset.mul_sum,mul_left_comm]

theorem avg_div (p : ℝ[X]) (f : ℕ → ℝ) (c : ℝ) :
    avg p (fun k => f k / c) = avg p f / c := by
  simp [avg,Polynomial.sum_def,div_eq_mul_inv,Finset.sum_mul,mul_assoc]

variable {I : Type*} [DecidableEq I]
def law (a : I → ℝ) (s : Finset I) : ℝ[X] :=
  ∏ i ∈ s, (C (1-a i) + C (a i) * X)
def mean (a : I → ℝ) (s : Finset I) : ℝ := ∑ i ∈ s, a i
def variance (a : I → ℝ) (s : Finset I) : ℝ := ∑ i ∈ s, a i * (1-a i)
def UnitRow (a : I → ℝ) : Prop := ∀ i, 0 ≤ a i ∧ a i ≤ 1

variable {a : I → ℝ} {i : I} {s : Finset I}

omit [DecidableEq I] in
@[simp] theorem law_empty (a : I → ℝ) : law a ∅ = 1 := by simp [law]

theorem split (a : I → ℝ) (hi : i ∉ s) (f : ℕ → ℝ) :
    avg (law a (insert i s)) f =
    (1-a i) * avg (law a s) f + a i * avg (law a s) (fun k => f (k+1)) := by
  rw [law,prod_insert hi,add_mul,avg_add_poly,avg_C,mul_assoc,avg_C,avg_X]
  rfl

theorem remove (a : I → ℝ) (hi : i ∈ s) (f : ℕ → ℝ) :
    avg (law a s) f =
    (1-a i) * avg (law a (s.erase i)) f + a i * avg (law a (s.erase i)) (fun k => f (k+1)) := by
  simpa [insert_erase hi] using split a (notMem_erase i s) f

theorem avg_const (a : I → ℝ) (s : Finset I) (c : ℝ) :
    avg (law a s) (fun _ => c) = c := by
  induction s using Finset.induction_on with
  | empty => rw [law_empty,avg_one]
  | @insert i s hi ih => rw [split a hi,ih]; ring

theorem avg_le (ha : UnitRow a) (s : Finset I) {f h : ℕ → ℝ} (hle : ∀ n, f n ≤ h n) :
    avg (law a s) f ≤ avg (law a s) h := by
  induction s using Finset.induction_on generalizing f h with
  | empty => rw [law_empty,avg_one,avg_one]; apply hle
  | @insert i s hi ih =>
    rw [split a hi,split a hi]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih hle) (sub_nonneg.mpr (ha i).2))
      (mul_le_mul_of_nonneg_left (ih fun n => hle (n+1)) (ha i).1)

theorem size_bias (a : I → ℝ) (s : Finset I) (f : ℕ → ℝ) :
    avg (law a s) (fun k => k * f k) =
    ∑ i ∈ s, a i * avg (law a (s.erase i)) (fun k => f (k+1)) := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [avg_one]
  | @insert i s hi ih =>
    have hs : (fun k : ℕ => ((k+1:ℕ):ℝ) * f (k+1)) =
        (fun k : ℕ => k * f (k+1) + f (k+1)) := by
      funext k; push_cast; ring
    rw [split a hi,hs,avg_add,ih,ih,Finset.sum_insert hi,erase_insert hi]
    rw [mul_add,← add_assoc,add_comm,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hij : j ≠ i := ne_of_mem_of_not_mem hj hi
    rw [erase_insert_of_ne hij.symm,split a (notMem_mono (erase_subset j s) hi)]
    ring

theorem avg_size (a : I → ℝ) (s : Finset I) :
    avg (law a s) (fun k => (k:ℝ)) = mean a s := by
  simpa [avg_const,mean] using size_bias a s (fun _ => 1)

theorem cov (a : I → ℝ) (s : Finset I) (f : ℕ → ℝ) :
    avg (law a s) (fun k => k * f k) - mean a s * avg (law a s) f =
    ∑ i ∈ s, a i * (1-a i) * avg (law a (s.erase i)) (fun k => f (k+1) - f k) := by
  rw [size_bias,mean,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [avg_sub,remove a hi f]
  ring

end Mixed
