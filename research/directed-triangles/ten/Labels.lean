import SortFour

/-! Common labels and the two normal forms at order ten. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict.Tenth
noncomputable section
open scoped Classical

structure Board where
  V : Type
  fin : Fintype V
  r : V → V → Prop
  pack : @Packed V fin r
  order : @Fintype.card V fin = 10
  x : ℕ → V
  all : ∀ v, v = x 0 ∨ v = x 1 ∨ v = x 2 ∨ v = x 3 ∨ v = x 4 ∨
    v = x 5 ∨ v = x 6 ∨ v = x 7 ∨ v = x 8 ∨ v = x 9

instance (b : Board) : Fintype b.V := b.fin

def Board.atFin (b : Board) (i : Fin 10) := b.x i.val

theorem Board.bij (b : Board) : Function.Bijective b.atFin := by
  apply (Fintype.bijective_iff_surjective_and_card b.atFin).mpr
  refine ⟨?_,by simp [b.order]⟩
  intro v
  rcases b.all v with h|h|h|h|h|h|h|h|h|h
  · exact ⟨0,h.symm⟩
  · exact ⟨1,h.symm⟩
  · exact ⟨2,h.symm⟩
  · exact ⟨3,h.symm⟩
  · exact ⟨4,h.symm⟩
  · exact ⟨5,h.symm⟩
  · exact ⟨6,h.symm⟩
  · exact ⟨7,h.symm⟩
  · exact ⟨8,h.symm⟩
  exact ⟨9,h.symm⟩

theorem Board.inj (b : Board) {i j : ℕ} (hi : i < 10) (hj : j < 10)
    (h : b.x i = b.x j) : i = j :=
  congrArg Fin.val (b.bij.1 (a₁ := ⟨i,hi⟩) (a₂ := ⟨j,hj⟩) h)

structure Wide extends Board where
  forward : Branches r
  backward : Branches (rev r)
  out1 : r (x 0) (x 1)
  out2 : r (x 0) (x 2)
  out3 : r (x 0) (x 3)
  out4 : r (x 0) (x 4)
  in8 : r (x 8) (x 0)
  in9 : r (x 9) (x 0)
  n6 : x 6 ∈ @neutral V fin r (x 0)
  n7 : x 7 ∈ @neutral V fin r (x 0)
  s21 : ¬r (x 2) (x 1)
  s31 : ¬r (x 3) (x 1)
  s32 : ¬r (x 3) (x 2)
  s42 : ¬r (x 4) (x 2)
  s43 : ¬r (x 4) (x 3)
  s76 : ¬r (x 7) (x 6)
  s98 : ¬r (x 9) (x 8)
  cycle : r (x 4) (x 1) → r (x 1) (x 2) ∧ r (x 2) (x 3) ∧ r (x 3) (x 4)
  lastIn : r (x 5) (x 0) → ¬r (x 5) (x 8) ∧ ¬r (x 5) (x 9)
  lastN : ¬r (x 0) (x 5) → ¬r (x 5) (x 0) → ¬r (x 5) (x 6) ∧ ¬r (x 5) (x 7)

structure Thin extends Board where
  single : Single r (x 0) (x 1)
  out2 : r (x 1) (x 2)
  out3 : r (x 1) (x 3)
  out4 : r (x 1) (x 4)
  out5 : r (x 1) (x 5)
  in6 : r (x 6) (x 0)
  in7 : r (x 7) (x 0)
  in8 : r (x 8) (x 0)
  in9 : r (x 9) (x 0)
  cross : r (x 6) (x 2)
  step1 : r (x 2) (x 3)
  step2 : r (x 3) (x 4)
  s87 : ¬r (x 8) (x 7)
  s97 : ¬r (x 9) (x 7)
  s98 : ¬r (x 9) (x 8)

variable {V : Type} [Fintype V] {r : V → V → Prop}

theorem splitAt (k : Packed r) (x : V) (no : ∀ y, ¬Single r x y) (y : V) :
    ∃ z, r x z ∧ z ≠ y := by
  by_contra! hn
  obtain ⟨z,hz⟩ := card_pos.mp (k.good.out x)
  have xz := mem_firstNeighbors.mp hz
  exact no y (fun i => ⟨hn i,fun e => by rw [e,← hn z xz];exact xz⟩)

theorem minTwo (k : Packed r) (h : Branches r) (x : V) :
    2 ≤ (firstNeighbors r x).card := by
  obtain ⟨z,hz⟩ := card_pos.mp (k.good.out x)
  obtain ⟨w,hw,ne⟩ := h x z
  by_contra! hn
  exact ne (card_le_one.mp (by omega : (firstNeighbors r x).card ≤ 1) w
    (mem_firstNeighbors.mpr hw) z hz)

end
end Triangle.Strict.Tenth
