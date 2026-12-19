import SixSide
import Ten

/-! Label a packed obstruction of order eleven and define the comparisons used for symmetry reduction. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict.Order11
noncomputable section
open scoped Classical

structure Board where
  V : Type
  fin : Fintype V
  r : V → V → Prop
  pack : @Packed V fin r
  order : @Fintype.card V fin = 11
  x : ℕ → V
  all : ∀ v, v = x 0 ∨ v = x 1 ∨ v = x 2 ∨ v = x 3 ∨ v = x 4 ∨
    v = x 5 ∨ v = x 6 ∨ v = x 7 ∨ v = x 8 ∨ v = x 9 ∨ v = x 10

instance (b : Board) : Fintype b.V := b.fin

def Board.atFin (b : Board) (i : Fin 11) := b.x i.val

theorem Board.bij (b : Board) : Function.Bijective b.atFin := by
  apply (Fintype.bijective_iff_surjective_and_card b.atFin).mpr
  refine ⟨?_,by simp [b.order]⟩
  intro v
  rcases b.all v with h|h|h|h|h|h|h|h|h|h|h
  · exact ⟨0,h.symm⟩
  · exact ⟨1,h.symm⟩
  · exact ⟨2,h.symm⟩
  · exact ⟨3,h.symm⟩
  · exact ⟨4,h.symm⟩
  · exact ⟨5,h.symm⟩
  · exact ⟨6,h.symm⟩
  · exact ⟨7,h.symm⟩
  · exact ⟨8,h.symm⟩
  · exact ⟨9,h.symm⟩
  exact ⟨10,h.symm⟩

theorem Board.inj (b : Board) {i j : ℕ} (hi : i < 11) (hj : j < 11)
    (h : b.x i = b.x j) : i = j :=
  congrArg Fin.val (b.bij.1 (a₁ := ⟨i,hi⟩) (a₂ := ⟨j,hj⟩) h)

def Board.arc (b : Board) (i j : ℕ) := b.r (b.x i) (b.x j)

def swap (i j a : ℕ) := if a == i then j else if a == j then i else a

def Wins (r : ℕ → ℕ → Prop) (i j : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | (a,b)::l => (r (swap i j a) (swap i j b) → r a b) ∧
    ((r a b ↔ r (swap i j a) (swap i j b)) → Wins r i j l)

def word : List (ℕ × ℕ) :=
  [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(0,4),(4,0),(0,5),(5,0),(0,6),(6,0),(0,7),(7,0),(0,8),(8,0),(0,9),(9,0),(0,10),(10,0),
   (1,2),(2,1),(1,3),(3,1),(1,4),(4,1),(1,5),(5,1),(1,6),(6,1),(1,7),(7,1),(1,8),(8,1),(1,9),(9,1),(1,10),(10,1),
   (2,3),(3,2),(2,4),(4,2),(2,5),(5,2),(2,6),(6,2),(2,7),(7,2),(2,8),(8,2),(2,9),(9,2),(2,10),(10,2),
   (3,4),(4,3),(3,5),(5,3),(3,6),(6,3),(3,7),(7,3),(3,8),(8,3),(3,9),(9,3),(3,10),(10,3),
   (4,5),(5,4),(4,6),(6,4),(4,7),(7,4),(4,8),(8,4),(4,9),(9,4),(4,10),(10,4),
   (5,6),(6,5),(5,7),(7,5),(5,8),(8,5),(5,9),(9,5),(5,10),(10,5),
   (6,7),(7,6),(6,8),(8,6),(6,9),(9,6),(6,10),(10,6),
   (7,8),(8,7),(7,9),(9,7),(7,10),(10,7),
   (8,9),(9,8),(8,10),(10,8),
   (9,10),(10,9)]

structure Opt extends Board where
  out : ∀ j : ℕ, 0 < j → j ≤ 4 → r (x 0) (x j)
  lex : ∀ i j : ℕ, i < 11 → j < 11 → Wins (fun a b => r (x a) (x b)) i j word

end
end Triangle.Strict.Order11
