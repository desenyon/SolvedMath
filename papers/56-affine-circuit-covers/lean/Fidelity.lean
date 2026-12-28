module
public import LineCovers

@[expose] public section
namespace Independent
open Set
abbrev F (d s : ℕ) := GaloisField 2 ((d+2)*s)
abbrev E (d s : ℕ) := Option (Fin d) → F d s

theorem lower_bounds (d s : ℕ) (hd : 2 ≤ d)
    (hs : 2*(d+1)^(d+1)*(2^(d+2))^(d+1) ≤ s) :
    let q := (2^(d+2))^s
    s < q^(d-1) ∧ Nat.card (E d s) = q^(d+1) ∧
    ∃ M : Matroid (E d s), M.E = univ ∧
      (∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V) (v : E d s → V),
        ∀ X, M.Indep X ↔ LinearIndepOn (ZMod 2) v X) ∧
      ¬M.Indep M.E ∧ (∃ X Y, M.Indep X ∧ M.Indep Y ∧ X ∪ Y = M.E) ∧
      (∀ R : Set (E d s × E d s),
        (∀ C, M.IsCircuit C → ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ (x,y) ∈ R) →
        q^(d-1) * M.E.ncard ≤ R.ncard) ∧
      (∀ (A : Type) (f : E d s → A),
        (∀ X, Set.InjOn f X → M.Indep X) →
        ∃ x, q^(d-1) ≤ (f ⁻¹' {f x}).ncard) ∧
      (∃ A B, M.IsBase A ∧ M.IsBase B ∧ A ∪ B = M.E ∧
        ∀ R : Set (E d s × E d s), R.ncard ≤ s * M.E.ncard →
          ∃ C ⊆ A ∪ B, M.IsCircuit C ∧
            ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (x,y) ∉ R) := by
  dsimp only
  let : Fintype (Lines.FieldAt d s) := Fintype.ofFinite _
  have hs' : Lines.start d ≤ s := hs
  have c : Nat.card (E d s) = ((2^(d+2))^s)^(d+1) := by
    change Nat.card (Lines.Pt d (Lines.FieldAt d s)) = _
    rw [Nat.card_eq_fintype_card]
    simp only [Lines.Pt,Lines.Axis,Fintype.card_fun,Fintype.card_option,Fintype.card_fin,
      Lines.count_field hs']
    rfl
  obtain ⟨a,b,h,z⟩ := Lines.obstruction hd hs'
  let M := Lines.geom d (Lines.FieldAt d s)
  have ground : M.E = univ := rfl
  have lower (R : Set (E d s × E d s)) (t : Lines.Covers M R) :
      ((2^(d+2))^s)^(d-1) * M.E.ncard ≤ R.ncard := by
    rw [ground,ncard_univ,Nat.card_eq_fintype_card]
    exact h R t
  refine ⟨Lines.grow s hd,c,M,ground,?_,a,b,lower,z,?_⟩
  · exact Lines.binary d (Lines.FieldAt d s)
  obtain ⟨X,Y,hx,hy,u⟩ := b
  obtain ⟨A,p,x⟩ := hx.exists_isBase_superset
  obtain ⟨B,q,y⟩ := hy.exists_isBase_superset
  have full : A ∪ B = univ :=
    eq_univ_iff_forall.mpr (fun i => union_subset_union x y (show i ∈ X ∪ Y by rw [u]; trivial))
  refine ⟨A,B,p,q,full.trans ground.symm,?_⟩
  intro R t
  have pos : 0 < M.E.ncard := by rw [ground,ncard_univ,c]; positivity
  have bad : ¬Lines.Covers M R := fun v =>
    (Nat.mul_lt_mul_of_pos_right (Lines.grow s hd) pos).not_ge ((lower R v).trans t)
  unfold Lines.Covers at bad
  push Not at bad
  obtain ⟨C,hc,hR⟩ := bad
  exact ⟨C,by rw [full]; exact subset_univ _,hc,hR⟩
