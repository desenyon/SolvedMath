module
public import S.Fibers
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Four
open Equiv Finset MvPolynomial Matrix
variable {K D : Type} [Fintype K] [Fintype D]
def gram (V : K → D → ℝ) := Matrix.of fun i j => ∑ d, V i d * V j d
def paired (V W : K → D → ℝ) := Matrix.of fun i j => ∑ d, V i d * W j d
def lf (v : D → ℝ) : MvPolynomial D ℝ := ∑ d, monomial (Finsupp.single d 1) (v d)
def powers (x : K → D) := ∑ i, Finsupp.single (x i) (1:ℕ)
def wt (V : K → D → ℝ) (x : K → D) := ∏ i, V i (x i)
def weight (p : D →₀ ℕ) : ℝ := ∏ d, ((p d).factorial : ℝ)

omit [Fintype K] [Fintype D] in
theorem prod_mono (s : Finset K) (x : K → D →₀ ℕ) (a : K → ℝ) :
    ∏ i ∈ s, monomial (x i) (a i) =
    monomial (∑ i ∈ s, x i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero']
  | @insert j s hj ih => rw [prod_insert hj,ih,monomial_mul_monomial,sum_insert hj,prod_insert hj]

theorem expand [DecidableEq K] (V : K → D → ℝ) :
    ∏ i, lf (V i) = ∑ x : K → D, monomial (powers x) (wt V x) := by
  simp only [lf]
  rw [Fintype.prod_sum (κ:=fun _ => D)]
  exact sum_congr rfl fun x _ => prod_mono _ (fun i => Finsupp.single (x i) 1) (fun i => V i (x i))

variable [DecidableEq K] [DecidableEq D]
omit [Fintype D] [DecidableEq K] in
theorem powers_eq (x : K → D) (d : D) :
    powers x d = Fintype.card {i // x i = d} := by
  simp [powers,Finsupp.finsetSum_apply,Finsupp.single_apply,Fintype.card_subtype]

theorem count_matches (x y : K → D) :
    (Fintype.card {σ : Perm K // y = x ∘ σ}:ℝ) =
    if powers y = powers x then weight (powers x) else 0 := by
  rw [match_card]
  simp only [← powers_eq]
  split
  next h => simp [h,weight]
  next h =>
    obtain ⟨d,hd⟩ : ∃ d, powers y d ≠ powers x d :=
      not_forall.mp fun g => h (Finsupp.ext g)
    exact prod_eq_zero (mem_univ d) (ite_eq_right hd)

omit [DecidableEq D] in
theorem paired_words (V W : K → D → ℝ) :
    (paired V W).permanent =
    ∑ x : K → D, wt V x * ∑ σ : Perm K, wt W (x ∘ σ) := by
  simp only [paired,permanent,of_apply,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [Fintype.prod_sum (κ:=fun _ => D)]
  symm
  apply Fintype.sum_equiv (arrowCongr σ.symm (Equiv.refl D))
  intro x
  change wt V x * wt W (x ∘ σ) = ∏ i, V (σ i) (x (σ i))*W i (x (σ i))
  rw [prod_mul_distrib,Equiv.prod_comp σ (fun i => V i (x i))]
  rfl

theorem paired_coeff (V W : K → D → ℝ) :
    (paired V W).permanent =
    ∑ x : K → D, wt V x * (weight (powers x) * (∏ i, lf (W i)).coeff (powers x)) := by
  rw [paired_words,expand]
  refine sum_congr rfl fun x _ => congrArg (wt V x * ·) ?_
  rw [←sum_matches x (wt W),coeff_sum,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [count_matches,coeff_monomial]
  split <;> simp

theorem paired_sum {J : Type} (V W : K → D → ℝ)
    (s : Finset J) (p : J → D →₀ ℕ) (a : J → ℝ)
    (h : ∏ i, lf (W i) = ∑ j ∈ s, monomial (p j) (a j)) :
    (paired V W).permanent =
      ∑ j ∈ s, weight (p j) * a j * (∏ i, lf (V i)).coeff (p j) := by
  rw [paired_coeff]
  conv_lhs => simp only [h,coeff_sum,coeff_monomial,mul_sum]
  conv_rhs => simp only [expand,coeff_sum,coeff_monomial,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun x _ => ?_
  by_cases e : p j = powers x
  · rw [e,ite_eq_left rfl,ite_eq_left rfl]
    ring
  · simp [e,Ne.symm e]

theorem paired_diag {J : Type} (V W : K → D → ℝ)
    (s : Finset J) (p : J → D →₀ ℕ) (a : J → ℝ)
    (h : ∏ i, lf (W i) = ∑ j ∈ s, monomial (p j) (a j))
    (b : J → ℝ) (g : ∏ i, lf (V i) = ∑ j ∈ s, monomial (p j) (b j))
    (inj : Set.InjOn p s) :
    (paired V W).permanent = ∑ j ∈ s, weight (p j) * a j * b j := by
  rw [paired_sum V W s p a h,g]
  refine sum_congr rfl fun j hj => ?_
  rw [coeff_sum,sum_eq_single_of_mem j hj,coeff_monomial,ite_eq_left rfl]
  · intro k hk ne
    exact (coeff_monomial _ _ _).trans (ite_eq_right (fun e => ne (inj hk hj e)))

theorem gram_diag {J : Type} (V : K → D → ℝ)
    (s : Finset J) (p : J → D →₀ ℕ) (a : J → ℝ)
    (h : ∏ i, lf (V i) = ∑ j ∈ s, monomial (p j) (a j))
    (inj : Set.InjOn p s) :
    (gram V).permanent = ∑ j ∈ s, weight (p j) * a j ^ 2 := by
  simp only [sq,←mul_assoc]
  exact paired_diag V V s p a h a h inj
end Four
