module
public import Universality

@[expose] public section
noncomputable section
namespace Independent
open Finset Filter Topology
open scoped Classical

theorem universality (F : Type) [Field F] [Fintype F] (odd : (2:F) ≠ 0) :
    let q : ℝ := Fintype.card F
    let P := fun n (p : Fin n → Fin n → F → ℝ) (z : F) =>
      ∑ X : Matrix (Fin n) (Fin n) F,
        (∏ i, ∏ j, p i j (X i j)) *
          (if (∑ σ : Equiv.Perm (Fin n), ∏ i, X i (σ i)) = z then (1:ℝ) else 0)
    (∀ (D : Set F) (b : F), b ≠ 0 → b ∈ D →
      (∀ K : Subfield F, (∀ d ∈ D, d/b ∈ K) → K = ⊤) →
      ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n : ℕ in atTop, ∀ p : Fin n → Fin n → F → ℝ,
          (∀ i j x, 0 ≤ p i j x) → (∀ i j, ∑ x, p i j x = 1) →
          (∀ i j, ∀ d ∈ D, η ≤ ∑ x, min (p i j x) (p i j (x+d))) →
          ∀ z : F, |P n p z - 1/q| ≤ ε) ∧
    (∀ μ : F → ℝ, (∀ x, 0 ≤ μ x) → ∑ x, μ x = 1 →
      (∃ u v, u ≠ v ∧ 0 < μ u ∧ 0 < μ v) →
      (Nat.Prime (Fintype.card F) ∨
        ∀ (K : Subfield F) (u b : F), b ≠ 0 →
          (∀ x, 0 < μ x → (x-u)/b ∈ K) → K = ⊤) →
      ∀ z : ℕ → F, Tendsto (fun n => P n (fun _ _ => μ) (z n)) atTop (𝓝 (1/q))) ∧
    (∃ α : ℝ, 1/q < α ∧ Tendsto (fun n => 1 - ∏ j ∈ range n, (1 - (1/q)^(j+1)))
      atTop (𝓝 α)) := by
  intro q P
  have exactP (n) (L : Expo.Laws F n n) (z : F) :
      P n (fun i j => (L i j).wt) z = Expo.mass (Expo.entries L) Expo.pm z := by
    symm
    apply Fintype.sum_equiv Matrix.of
    intro A
    have h : (∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i)) = Expo.pm A :=
      Matrix.permanent_transpose (Matrix.of A)
    simp only [Matrix.of_apply,h]
    rfl
  have q₁ : 1 < q := by unfold q;exact_mod_cast Fintype.one_lt_card (α:=F)
  refine ⟨?_,?_,Expo.separation q₁⟩
  · intro D b nz hb gen η hη ε hε
    have hq : 0 < q := by linarith
    let M : Expo.Mix F := ⟨D,b,nz,hb,gen,min 1 (η/q),
      lt_min zero_lt_one (div_pos hη hq),min_le_left _ _⟩
    filter_upwards [Expo.uniform_limit M odd hε] with n hn
    intro p hp hs h z
    let L : Expo.Laws F n n := fun i j => ⟨p i j,hp i j,hs i j⟩
    have g : Expo.Valid M L := by
      intro i j d hd
      have w : q * min 1 (η/q) ≤ η :=
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hq.le).trans_eq (mul_div_cancel₀ _ hq.ne')
      exact w.trans (h i j d hd)
    exact (congrArg (fun y => |y - 1/q|) (exactP n L z)).le.trans (hn L g z)
  intro μ hp hs h gen z
  let p : Expo.Dist F := ⟨μ,hp,hs⟩
  have e (n) : P n (fun _ _ => μ) (z n) =
      Expo.mass (Expo.entries (fun _ _ => p : Expo.Laws F n n)) Expo.pm (z n) :=
    exactP n (fun _ _ => p) _
  simp only [e]
  exact Expo.iid_limit odd p h gen z
