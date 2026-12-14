import Ramsey.Criterion

/-! Reduction to the local constraints used for the finite certificates. -/
namespace DoubleStar
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] (G : Coloring V (Fin 3))

def heavy (x : V) (c : Fin 3) (a : ℕ) :=
  a + 1 ≤ ((univ.erase x).filter fun y => G.col x y = c).card

lemma heavy_iff (a : ℕ) (size : Fintype.card V = 2*a+2) (x : V) (c : Fin 3) :
    heavy G x c a ↔ (D G x c).card ≤ a := by
  have p := filter_card_add_filter_neg_card_eq_card (s:=univ.erase x) (fun y => G.col x y = c)
  have e : D G x c = ((univ.erase x).filter fun y => ¬ G.col x y = c) := by
    ext i; simp [ne_eq]
  rw [card_erase_of_mem (mem_univ x),card_univ] at p
  rw [e]; unfold heavy; omega

lemma missing_iff (a : ℕ) (size : Fintype.card V = 2*a+2) (x y : V) (c : Fin 3)
    (ne : x ≠ y) (h : G.col x y ≠ c) :
    (D G x c ∪ D G y c).card ≤ 2*a+1 ↔ ∃ z, Common G x y c z := by
  have xx : x ∈ D G y c := (memD G).mpr ⟨ne,by rw [G.symm]; exact h⟩
  have yy : y ∈ D G x c := (memD G).mpr ⟨ne.symm,h⟩
  constructor
  · intro p
    obtain ⟨z,_,hz⟩ := exists_mem_not_mem_of_card_lt_card
      (show (D G x c ∪ D G y c).card < (univ : Finset V).card by rw [card_univ]; omega)
    have zx : z ≠ x := by rintro rfl; exact hz (mem_union_right _ xx)
    have zy : z ≠ y := by rintro rfl; exact hz (mem_union_left _ yy)
    simp [zx,zy] at hz
    exact ⟨z,zx,zy,hz⟩
  · rintro ⟨z,_,_,l,r⟩
    have nz : z ∉ D G x c ∪ D G y c := by simp [l,r]
    have q := card_le_univ (insert z (D G x c ∪ D G y c))
    rw [card_insert_of_not_mem nz] at q
    omega

theorem spanning (a : ℕ) (size : Fintype.card V = 2*a+2) :
    ¬Contains G a a ↔ ∀ x y c, x ≠ y →
      G.col x y = c ∨ heavy G x c a ∨ heavy G y c a ∨ ∃ z, Common G x y c z := by
  rw [criterion]
  constructor
  · intro h x y c ne
    by_cases g : G.col x y = c
    · exact Or.inl g
    right
    rw [heavy_iff G a size,heavy_iff G a size,← missing_iff G a size x y c ne g]
    exact h x y c ne g
  · intro h x y c ne g
    rw [← heavy_iff G a size,← heavy_iff G a size,missing_iff G a size x y c ne g]
    exact (h x y c ne).resolve_left g
end DoubleStar
