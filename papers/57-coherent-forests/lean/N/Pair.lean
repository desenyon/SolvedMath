module
public import N.Three

@[expose] public section
noncomputable section
namespace Coherent
open Set
open scoped Classical
variable {E V : Type} {X Y D : Set E} {G : Ends E V} {a b c : E} {v : V}

variable [Finite E] [Finite V]

theorem few (h : Near X Y) (l : Sparse G 2 X) (r : Sparse G 2 Y)
    (ih : Below E V (X ∪ Y).ncard)
    (w : a ∈ star G v (X ∪ Y)) (s : star G v (X ∪ Y) ⊆ {a,b}) : Solved G X Y := by
  let S := star G v (X ∪ Y)
  have t : (X \ S) ∪ (Y \ S) ⊂ X ∪ Y := by
    have p := w.1
    change a ∈ S at w
    grind
  have sub (U L : Set E) (p : (U \ L).Subsingleton) : ((U \ S) \ (L \ S)).Subsingleton :=
    fun _ i _ j => p ⟨i.1.1,fun g => i.2 ⟨g,i.1.2⟩⟩ ⟨j.1.1,fun g => j.2 ⟨g,j.1.2⟩⟩
  obtain ⟨f,x,y⟩ := ih G _ _ (ncard_lt_ncard t) ⟨sub X Y h.1,sub Y X h.2⟩
    (sparse_sub l sdiff_subset) (sparse_sub r sdiff_subset)
  let g (e : E) := if hit G v e then decide (e = a) else f e
  have j (D : Set E) (u : D ⊆ X ∪ Y) (p : Sparse G 2 D) (k : Colors G (D \ S) f) :
      Colors G D g := by
    apply lift (v := v) p k
    · intro e he ne
      exact ⟨⟨he,fun z => ne z.2⟩,rfl,by simp [g,ne]⟩
    intro m n dm dn pm pn ne eq
    have d := s (show m ∈ S from ⟨u dm,pm⟩)
    have e := s (show n ∈ S from ⟨u dn,pn⟩)
    simp only [g,pm,pn,↓reduceIte,decide_eq_decide] at eq
    simp only [mem_insert_iff,mem_singleton_iff] at d e
    grind
  exact ⟨g,j X subset_union_left l x,j Y subset_union_right r y⟩

theorem pair (G : Ends E V) (X Y : Set E) (h : Near X Y)
    (l : Sparse G 2 X) (r : Sparse G 2 Y) : Solved G X Y := by
  suffices z : ∀ n, Below E V n from z _ G X Y (Nat.lt_succ_self _) h l r
  intro n
  induction n with
  | zero => intro _ _ _ t; omega
  | succ n ih =>
    intro G X Y t h l r
    have g : Below E V (X ∪ Y).ncard := fun G X Y e => ih G X Y (by omega)
    by_cases u : (X ∪ Y).Nonempty
    · obtain ⟨v,d,p⟩ := small h l r u
      have z := (ncard_pos (by toFinite_tac)).mpr d
      let m := (star G v (X ∪ Y)).ncard
      rcases (show m = 1 ∨ m = 2 ∨ m = 3 by unfold m; omega) with w|w|w
      · obtain ⟨a,i⟩ := ncard_eq_one.mp w
        exact few (a := a) (b := a) (v := v) h l r g (by rw [i]; simp) (by rw [i]; simp)
      · obtain ⟨a,b,_,i⟩ := ncard_eq_two.mp w
        exact few (a := a) (b := b) (v := v) h l r g (by rw [i]; simp) i.le
      obtain ⟨a,b,c,ab,ac,bc,i⟩ := ncard_eq_three.mp w
      have da : hit G v a := (show a ∈ star G v (X ∪ Y) by rw [i]; simp).2
      have db : hit G v b := (show b ∈ star G v (X ∪ Y) by rw [i]; simp).2
      have dc : hit G v c := (show c ∈ star G v (X ∪ Y) by rw [i]; simp).2
      rcases choosePair l r da db dc ab ac bc with j|j|j
      · exact three h l r g i ab j
      · exact three h l r g (show star G v (X ∪ Y) = {a,c,b} by rw [i]; grind) ac j
      exact three h l r g (show star G v (X ∪ Y) = {b,c,a} by rw [i]; grind) bc j
    have w (D : Set E) (a : D ⊆ X ∪ Y) : Colors G D (fun _ => false) := by
      intro i W p
      have e : occ G (part D (fun _ => false) i) W = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun j k => u ⟨j,a k.1.1⟩
      rw [e,ncard_empty,one_mul]
      exact (ncard_pos (by toFinite_tac)).mpr p
    exact ⟨_,w X subset_union_left,w Y subset_union_right⟩
