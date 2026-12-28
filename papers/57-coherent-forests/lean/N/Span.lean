module
public import N.Block

@[expose] public section
noncomputable section
namespace Coherent
open Set
open scoped Classical
variable {E V : Type} {X Y D : Set E} {G : Ends E V} {a b c : E} {v : V}

variable [Finite E] [Finite V]

omit [Finite V] in
theorem endpoints (h : Forest G X) (p : a ∈ X) :
    ∃ W, In G a W ∧ Tight G 1 X W := by
  have u : In G a {(G a).1,(G a).2} := ⟨Or.inl rfl,Or.inr rfl⟩
  have z := forest h (inside u)
  have m := (ncard_pos (by toFinite_tac)).mpr (show (occ G X {(G a).1,(G a).2}).Nonempty from ⟨_,p,u⟩)
  have y := ncard_eq_two.mpr (show ∃ x y, x ≠ y ∧ ({(G a).1,(G a).2} : Set V) = {x,y} from ⟨_,_,distinct h p,rfl⟩)
  exact ⟨_,u,by unfold Tight; rw [one_mul]; omega⟩

theorem count_span (G : Ends E V) (X Y : Set E)
    (h : Forest G X) (k : Forest G Y)
    (s : ∀ e ∈ Y, ∃ W, In G e W ∧ Tight G 1 X W) : Y.ncard ≤ X.ncard := by
  suffices f : ∀ n, ∀ I J : Set E, J.ncard < n → Forest G I → Forest G J →
      (∀ e ∈ J, ∃ W, In G e W ∧ Tight G 1 I W) → J.ncard ≤ I.ncard from
    f _ X Y (Nat.lt_succ_self _) h k s
  intro n
  induction n with
  | zero => intro _ _ l; omega
  | succ n ih =>
    intro I J l i j w
    by_cases p : J.Nonempty
    · obtain ⟨a,t⟩ := p
      let S := {W | In G a W ∧ Tight G 1 I W}
      obtain ⟨W,⟨e,b⟩,g⟩ := (toFinite S).exists_maximal (w a t)
      have o (U : Set V) (r : Tight G 1 I U) (u : (W ∩ U).Nonempty) : U ⊆ W := by
        have y := g (show W ∪ U ∈ S from ⟨grow e subset_union_left,(combine i b r u).1⟩)
          subset_union_left
        exact subset_union_right.trans y
      have m : (J \ occ G J W).ncard < J.ncard :=
        ncard_lt_ncard ⟨sdiff_subset,fun q => (q t).2 ⟨t,e⟩⟩
      have q : (J \ occ G J W).ncard ≤ (I \ occ G I W).ncard := by
        apply ih _ _ (by omega) (sparse_sub i sdiff_subset) (sparse_sub j sdiff_subset)
        intro x hx
        obtain ⟨U,u,r⟩ := w x hx.1
        have z : ¬(W ∩ U).Nonempty := fun v => hx.2 ⟨hx.1,grow u (o U r v)⟩
        have y : occ G (I \ occ G I W) U = occ G I U := by
          refine Subset.antisymm (fun _ c => ⟨c.1.1,c.2⟩) ?_
          exact fun _ c => ⟨⟨c.1,fun a => z (inside (both a.2 c.2))⟩,c.2⟩
        exact ⟨U,u,by unfold Tight; rw [y]; exact r⟩
      have j' := forest j (inside e)
      have ji := ncard_sdiff_add_ncard J (occ G J W)
      have ii := ncard_sdiff_add_ncard I (occ G I W)
      rw [union_eq_self_of_subset_right occ_sub] at ji ii
      simp only [Tight,one_mul] at b
      omega
    rw [not_nonempty_iff_eq_empty.mp p,ncard_empty]
    exact Nat.zero_le _
