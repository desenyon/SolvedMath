import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! Uniform finite averages and sign variables. -/
noncomputable section
namespace Stars
open Finset
variable {X Y K : Type} [Fintype X] [Fintype Y] [Field K]

def av (f : X → K) : K := (∑ i, f i) / Fintype.card X

theorem cong {f g : X → K} (h : ∀ x, f x = g x) : av f = av g := congrArg av (funext h)

theorem av_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (by positivity)

theorem av_add (f g : X → K) : av (fun i => f i + g i) = av f + av g := by
  simp [av, sum_add_distrib, add_div]

theorem av_mul (a : K) (f : X → K) : av (fun i => a * f i) = a * av f := by
  simp [av, ← mul_sum, mul_div_assoc]

theorem av_rmul (a : K) (f : X → K) : av (fun i => f i * a) = av f * a := by
  simp [av, ← sum_mul, div_mul_eq_mul_div]

theorem av_swap (f : X → Y → K) : av (fun x => av (f x)) = av (fun y => av fun x => f x y) := by
  simp only [av, ← sum_div]
  rw [sum_comm, div_right_comm]

omit [Fintype Y] in
theorem av_sum (s : Finset Y) (f : X → Y → K) :
    av (fun x => ∑ y ∈ s, f x y) = ∑ y ∈ s, av (fun x => f x y) := by
  simp only [av, ← sum_div]
  rw [sum_comm]

@[simp] theorem av_const [CharZero K] [Nonempty X] (c : K) : av (fun _ : X => c) = c := by
  simp only [av, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_comm, mul_div_cancel_right₀ _ (by exact_mod_cast Fintype.card_ne_zero)]

theorem av_bool (f : Bool → K) : av f = (f false + f true) / 2 := by
  simp [av, Fintype.sum_bool, add_comm]

theorem av_pi [DecidableEq X] (f : X → Bool → K) :
    av (fun b : X → Bool => ∏ i, f i (b i)) = ∏ i, av (f i) := by
  simp only [av, ← Fintype.prod_sum f, Fintype.card_fun, Nat.cast_pow, prod_div_distrib,
    prod_const, card_univ]

theorem av_sub [CharZero K] [DecidableEq X] (s : Finset X) (f : X → Bool → K) :
    av (fun b : X → Bool => ∏ i ∈ s, f i (b i)) = ∏ i ∈ s, av (f i) := by
  have e := av_pi (fun i b => if i ∈ s then f i b else 1)
  have a : ∀ i, av (fun b => if i ∈ s then f i b else 1) = if i ∈ s then av (f i) else 1 := by
    intro i; by_cases h : i ∈ s <;> simp [h]
  simp only [a, ← prod_filter] at e
  simpa using e

def sgn (b : Bool) : ℝ := if b then -1 else 1

def shift (t x : X → Bool) : X → Bool := fun i => xor (t i) (x i)

theorem av_shift (t : X → Bool) (f : (X → Bool) → K) [DecidableEq X] :
    av (fun x => f (shift t x)) = av f := by
  have inv : Function.Involutive (shift t) := by
    intro x; funext i; simp [shift]
  unfold av
  exact congrArg (fun z => z / (Fintype.card (X → Bool) : K)) (Equiv.sum_comp inv.toPerm f)

theorem av_pos [Nonempty X] {f : X → ℝ} (h : ∀ i, 0 < f i) : 0 < av f :=
  div_pos (sum_pos (fun i _ => h i) univ_nonempty) (by positivity)

theorem av_nn {f : X → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ av f :=
  div_nonneg (sum_nonneg (fun i _ => h i)) (by positivity)

end Stars
