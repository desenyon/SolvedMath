module
public import M.Predict
public import M.Triple
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace Modulus
open Finset Equiv Real
variable {I : Type} [Fintype I] [LinearOrder I]

def free (τ σ : Perm I) (i j : I) := τ i ≤ τ (σ.symm j)

instance (τ σ : Perm I) (i j : I) : Decidable (free τ σ i j) :=
  inferInstanceAs (Decidable (τ i ≤ τ (σ.symm j)))

omit [Fintype I] in
theorem past_free {τ σ ρ : Perm I} {i : I} (h : Past τ i σ ρ) (j : I) :
    free τ σ i j ↔ free τ ρ i j := by
  unfold free
  constructor
  · intro hx
    by_contra! hl
    have he := h (ρ.symm j) hl
    rw [apply_symm_apply] at he
    rw [←he,symm_apply_apply] at hx
    exact hl.not_ge hx
  · intro hx
    by_contra! hl
    have he := h (σ.symm j) hl
    rw [apply_symm_apply] at he
    rw [he,symm_apply_apply] at hx
    exact hl.not_ge hx

def available (y : I → ℝ) (τ σ : Perm I) (i j : I) : ℝ :=
  if free τ σ i j then y j else 0

def stock (y : I → ℝ) (τ σ : Perm I) (i : I) := ∑ j, available y τ σ i j

omit [Fintype I] in
@[simp] theorem actual (y : I → ℝ) (τ σ : Perm I) (i : I) :
    available y τ σ i (σ i) = y (σ i) := by simp [available,free]

omit [Fintype I] in
theorem available_nn {y : I → ℝ} (h : ∀ j, 0 ≤ y j) (τ σ : Perm I) (i j : I) :
    0 ≤ available y τ σ i j := by
  unfold available
  split
  · exact h _
  · exact le_rfl

theorem stock_pos {y : I → ℝ} (h : ∀ j, 0 ≤ y j) (τ σ : Perm I) (i : I)
    (hy : 0 < y (σ i)) : 0 < stock y τ σ i :=
  sum_pos' (fun j _ => available_nn h _ _ _ _)
    ⟨σ i,mem_univ _,by rw [actual]; exact hy⟩

structure Bet (τ : Perm I) where
  d : Perm I → I → I → ℝ
  binary : ∀ σ i j, d σ i j = 0 ∨ d σ i j = 1
  causal : ∀ {σ ρ i}, Past τ i σ ρ → ∀ j, d σ i j = d ρ i j

variable {τ : Perm I}

def adj (x : ℝ) := 1 - (6/7)*x

theorem adj_pos {x : ℝ} (h : x = 0 ∨ x = 1) : 0 < adj x := by
  rcases h with rfl|rfl <;> norm_num [adj]

theorem adj_log {x : ℝ} (h : x = 0 ∨ x = 1) : -2*x ≤ log (adj x) := by
  rcases h with rfl|rfl
  · simp [adj]
  norm_num [adj]
  have he : (7:ℝ) ≤ exp 2 := by
    rw [show (2 : ℝ) = 1+1 by norm_num,exp_add]
    nlinarith [exp_one_gt_d9]
  have hh := log_le_log (by norm_num) he
  rw [log_exp] at hh
  rw [one_div,log_inv]
  linarith

namespace Bet
variable (B : Bet τ) (P : I → I → ℝ)

def stake (σ : Perm I) (i j : I) :=
  available (P i) τ σ i j * adj (B.d σ i j)

omit [Fintype I] in
theorem stake_nn (hn : ∀ i j, 0 ≤ P i j) (σ : Perm I) (i j : I) :
    0 ≤ B.stake P σ i j :=
  mul_nonneg (available_nn (hn i) τ σ i j) (adj_pos (B.binary σ i j)).le

def forecast (hn : ∀ i j, 0 ≤ P i j) : Predictor τ where
  prob σ i j := B.stake P σ i j / ∑ k, B.stake P σ i k
  nn σ i j := div_nonneg (B.stake_nn P hn σ i j)
    (sum_nonneg fun k _ => B.stake_nn P hn σ i k)
  budget σ i := by
    rw [←sum_div]
    exact div_self_le_one _
  causal := by
    intro σ ρ i h j
    have hh (k) : B.stake P σ i k = B.stake P ρ i k := by
      simp only [stake,available,past_free h k,B.causal h k]
    simp only [hh]

theorem stake_pos (hn : ∀ i j, 0 ≤ P i j) (σ : Perm I) (i : I)
    (hp : 0 < P i (σ i)) : 0 < B.stake P σ i (σ i) ∧ 0 < ∑ k, B.stake P σ i k := by
  have hs : 0 < B.stake P σ i (σ i) := by
    rw [stake,actual]
    exact mul_pos hp (adj_pos (B.binary _ _ _))
  exact ⟨hs,sum_pos' (fun k _ => B.stake_nn P hn σ i k) ⟨_,mem_univ _,hs⟩⟩

end Bet
end Modulus
