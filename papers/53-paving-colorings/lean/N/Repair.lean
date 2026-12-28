module
public import N.Three
public import N.Partner

@[expose] public section
noncomputable section
namespace Joint
open Set
open scoped Classical

variable {α : Type} [Finite α] {r : ℕ} {A B Q H : Set α} {F G : Set (Set α)}

theorem many (s : Sparse F r) (m : Sparse G r)
    (t : A.ncard = r) (w : B.ncard = r) (d : Disjoint A B)
    (g : Good F A) (h : Good F B) (j : Good G B) (v : Q ⊆ B) (l : 3 ≤ Q.ncard) :
    ∃ a ∈ A, ∃ b ∈ Q, Good F (move A a b) ∧ Good F (move B b a) ∧ Good G (move B b a) := by
  let X (a : α) := {b ∈ Q | ¬Good F (move A a b)}
  let Y (a : α) := {b ∈ Q | ¬Good F (move B b a)}
  let Z (a : α) := {b ∈ Q | ¬Good G (move B b a)}
  have y (a) (ha : a ∈ A) : (Y a).ncard ≤ 1 :=
    (ncard_le_one).mpr fun _ i _ k => s.unique w h (disjoint_left.mp d ha) i.2 k.2
  have z (a) (ha : a ∈ A) : (Z a).ncard ≤ 1 :=
    (ncard_le_one).mpr fun _ i _ k => m.unique w j (disjoint_left.mp d ha) i.2 k.2
  by_contra! fail
  have p (a) (ha : a ∈ A) : ∃ b ∈ Q, ¬Good F (move A a b) := by
    obtain ⟨b,hb,i,k⟩ := two_small (y a ha) (z a ha) l
    exact ⟨b,hb,fun f => k ⟨hb,fail a ha b hb f (by by_contra u; exact i ⟨hb,u⟩)⟩⟩
  have u (b) (hb : b ∈ Q) : {a ∈ A | ¬Good F (move A a b)}.ncard ≤ 1 :=
    (ncard_le_one).mpr fun _ i _ k => s.unique t g (disjoint_right.mp d (v hb)) i.2 k.2
  obtain ⟨qr,x⟩ := tight t w v p (fun b hb _ i _ k a c =>
    (ncard_le_one_iff).mp (u b hb) ⟨i,a⟩ ⟨k,c⟩)
  obtain ⟨a,ha⟩ := (ncard_pos).mp (show 0 < A.ncard by omega)
  have sub : Q ⊆ X a ∪ Y a ∪ Z a := by
    intro b hb
    by_cases i : Good F (move A a b)
    · by_cases k : Good F (move B b a)
      · exact Or.inr ⟨hb,fail a ha b hb i k⟩
      exact Or.inl (Or.inr ⟨hb,k⟩)
    exact Or.inl (Or.inl ⟨hb,i⟩)
  have eq : r = 3 := by
    have := ncard_le_ncard sub
    have := ncard_union_le (X a ∪ Y a) (Z a)
    have := ncard_union_le (X a) (Y a)
    have : (X a).ncard ≤ 1 := x a ha
    have := y a ha
    have := z a ha
    omega
  obtain ⟨b,hb,i,k⟩ := two_small (x a ha) (z a ha) l
  apply cross (eq ▸ s) d v (by omega) l p x u ha hb
  intro e
  exact k ⟨hb,fail a ha b hb (by by_contra f; exact i ⟨hb,f⟩) e⟩

theorem repair (s : Sparse F r) (m : Sparse G r)
    (t : A.ncard = r) (w : B.ncard = r) (d : Disjoint A B)
    (g : Good F A) (h : Good F B) (j : H ∈ G) (i : A ⊆ H) (l : 2 ≤ (B \ H).ncard) :
    ∃ a ∈ A, ∃ b ∈ B, Good F (move A a b) ∧ Good F (move B b a) ∧
      Good G (move A a b) ∧ (Good G B → Good G (move B b a)) := by
  by_cases u : Good G B ∧ 3 ≤ (B \ H).ncard
  · obtain ⟨a,ha,b,hb,x,y,z⟩ := many s m t w d g h u.1 sdiff_subset u.2
    exact ⟨a,ha,b,hb.1,x,y,m.exit j i t hb.2 a,fun _ => z⟩
  obtain ⟨b,hb⟩ := (ncard_pos).mp (show 0 < (B \ H).ncard by omega)
  obtain ⟨a,ha,x,y⟩ := s.partner t w g h (disjoint_right.mp d hb.1) hb.1
  refine ⟨a,ha,b,hb.1,x,y,m.exit j i t hb.2 a,fun f => ?_⟩
  exact m.donor j w (by have : ¬ 3 ≤ (B \ H).ncard := fun z => u ⟨f,z⟩; omega) hb (i ha) (disjoint_left.mp d ha)
