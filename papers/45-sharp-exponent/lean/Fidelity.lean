module
public import SharpExponent

@[expose] public section
noncomputable section
namespace Independent
open Finset Filter Topology
open scoped Classical

theorem exact_exponent (F : Type) [Field F] [Fintype F] (odd : (2:F) ≠ 0) :
    let q : ℝ := Fintype.card F
    let P := fun (n : ℕ) (a : F) =>
      ((univ.filter (fun X : Matrix (Fin n) (Fin n) F =>
          (∑ σ : Equiv.Perm (Fin n), ∏ i, X i (σ i)) = a)).card:ℝ) / q^(n^2)
    (∀ n : ℕ, 2 ≤ n → ∀ a : F, (1/q)^(n+1) ≤ |P n a - 1/q|) ∧
    (∀ L : ℝ, 1/q < L → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, ∀ a : F, |P n a - 1/q| ≤ C*L^n) ∧
    (∀ a : ℕ → F, Tendsto (fun n : ℕ => |P n (a n) - 1/q| ^ (1/(n:ℝ))) atTop (𝓝 (1/q))) := by
  intro q P
  have e (n) (a : F) : P n a = Expo.law n a := by
    rw [Expo.law_count]
    have g (X : Matrix (Fin n) (Fin n) F) :
        (∑ σ : Equiv.Perm (Fin n), ∏ i, X i (σ i)) = X.permanent :=
      Matrix.permanent_transpose X
    simp only [P,g]
    rfl
  constructor
  · intro n hn a
    rw [e,pow_succ',show q=Expo.size F from rfl]
    exact (Expo.gap_bound _ hn).1
  constructor
  · intro L hl
    obtain ⟨C,hc,t⟩ := Expo.exp_bound odd hl
    refine ⟨C,hc,?_⟩
    filter_upwards [eventually_ge_atTop 2,t] with n hn h
    intro a
    rw [e]
    exact (Expo.gap_bound _ hn).2.trans h
  intro a
  simp only [e,one_div]
  have h := Expo.sharp odd a
  simp only [one_div] at h
  exact h
