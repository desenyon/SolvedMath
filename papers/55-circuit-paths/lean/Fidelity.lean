module
public import CircuitPaths

@[expose] public section
namespace Independent
open Set

theorem circuit_paths (r n : ℕ) (h : n = 2^(r+14)) :
    ∃ (M : Matroid (Fin n ⊕ Fin n)) (v : (Fin n ⊕ Fin n) → (Fin n → ZMod 2)),
      M.E = univ ∧ (∀ X, M.Indep X ↔ LinearIndepOn (ZMod 2) v X) ∧
      M.IsBase (range Sum.inl) ∧ M.IsBase (range Sum.inr) ∧
      Disjoint (range (Sum.inl : Fin n → Fin n ⊕ Fin n)) (range Sum.inr) ∧
      range Sum.inl ∪ range Sum.inr = M.E ∧
      (∀ X, M.IsBase X → X.ncard = n) ∧
      ∀ f : (Fin n ⊕ Fin n) ≃ Fin (2*n),
        ∃ C, M.IsCircuit C ∧ ∀ x ∈ C, ∀ y ∈ C,
          (f x).val + 1 ≠ (f y).val ∧
          ¬ ((f x).val = 2*n-1 ∧ (f y).val = 0) := by
  obtain ⟨a,g⟩ := Block.uncovered r h
  refine ⟨Block.mat a,Block.fill a,rfl,fun _ => Block.linear_iff,
    Block.left a,Block.right a,?_,?_,?_,?_⟩
  · apply disjoint_left.mpr
    rintro x ⟨i,rfl⟩ ⟨j,hj⟩
    contradiction
  · change _ = univ
    ext x
    cases x <;> simp
  · intro X b
    rw [b.ncard_eq_ncard_of_isBase (Block.left a),ncard_range_of_injective Sum.inl_injective,
      Nat.card_fin]
  intro f
  obtain ⟨C,u,c⟩ := g f
  refine ⟨C,u,fun x hx y hy => ?_⟩
  have t := c x hx y hy
  unfold Block.nextTo at t
  omega
