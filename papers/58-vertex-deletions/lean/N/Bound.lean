module
public import N.Cuts

@[expose] public section
namespace Stars
open Finset

def Patch (v : V) (S : Finset V) :=
  S.Nonempty ∧ (sub G S (keep G v)).card + 2 = 2 * S.card

theorem fill {v : V} {S : Finset V} (A : Finset E)
    (n : S.Nonempty) (l : A.card + 2 = 2 * S.card)
    (w : ∀ e ∈ A, (G e).1 ≠ v ∧ (G e).2 ≠ v ∧ inSet G S e)
    {f : E → Bool} (h : Valid G v f) : Patch v S := by
  have r : A ⊆ sub G S (keep G v) := by
    intro e i
    obtain ⟨a,b,k⟩ := w e i
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,inside.mpr
      ⟨mem_erase.mpr ⟨a,mem_univ _⟩,mem_erase.mpr ⟨b,mem_univ _⟩⟩⟩,k⟩
  have g := card_le_card r
  have a := h false S n
  have b := h true S n
  rw [through] at a b
  have z := count (sub G S (keep G v)) f false
  simp only [Bool.not_false] at z
  exact ⟨n,by omega⟩

def More (v : V) (S U : Finset V) (A : Finset E) :=
  U.card < A.card ∧ ∀ e ∈ A, (G e).1 ≠ v ∧ (G e).2 ≠ v ∧
    inSet G (S ∪ U) e ∧ ¬inSet G S e

theorem forbid {f : E → Bool} {v : V} (h : Valid G v f) {S U : Finset V}
    {A : Finset E} (p : Patch v S) (q : More v S U A) (c : Bool) :
    ¬∀ e ∈ A, f e = c := by
  intro w
  let D := hue (sub G S (keep G v)) f c
  have a : D.card + 1 = S.card := balance h S p.1 p.2 c
  have j : Disjoint D A := disjoint_left.mpr fun e d b =>
    (q.2 _ b).2.2.2 (mem_filter.mp (mem_filter.mp d).1).2
  have g : D ∪ A ⊆ sub G (S ∪ U) (hue (keep G v) f c) := by
    intro e l
    apply mem_filter.mpr
    rcases mem_union.mp l with y|y
    · obtain ⟨d,u⟩ := mem_filter.mp y
      obtain ⟨k,z⟩ := mem_filter.mp d
      have b := inside.mp z
      exact ⟨mem_filter.mpr ⟨k,u⟩,inside.mpr ⟨mem_union_left _ b.1,mem_union_left _ b.2⟩⟩
    obtain ⟨i,b,u,_⟩ := q.2 e y
    have k : e ∈ keep G v := mem_filter.mpr ⟨mem_univ _,inside.mpr
      ⟨mem_erase.mpr ⟨i,mem_univ _⟩,mem_erase.mpr ⟨b,mem_univ _⟩⟩⟩
    exact ⟨mem_filter.mpr ⟨k,w e y⟩,u⟩
  have t := (card_le_card g).trans_lt
    ((h c (S ∪ U) (p.1.mono subset_union_left)).trans_le (card_union_le _ _))
  rw [card_union_of_disjoint j] at t
  have r := q.1
  omega

theorem notOne {f : E → Bool} (h : Valid G s f) (b : Bool) :
    ¬∀ i : I, f (rim i) = b := by
  intro z
  let U : Finset V := {0,1,2,3,4}
  let A : Finset E := {0,1,2,3,4}
  have q : A ⊆ sub G U (keep G s) := by unfold A U; decide +kernel
  have l : A ⊆ sub G U (hue (keep G s) f b) := by
    rw [through]
    intro e a
    have c : ∀ e ∈ A, ∃ i, e = rim i := by unfold A; decide +kernel
    obtain ⟨i,rfl⟩ := c e a
    exact mem_filter.mpr ⟨q a,z i⟩
  have t := (card_le_card l).trans_lt (h b U (by unfold U; decide))
  exact (show ¬ A.card < U.card by unfold A U; decide) t
