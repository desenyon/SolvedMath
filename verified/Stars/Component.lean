import Stars.Isomorphism
import Stars.Rate

/-! Restrict to the complement of a complete bipartite component. -/
noncomputable section
namespace Stars.Host
open Finset
variable {V E : Type} [DecidableEq V] (G : Host V E)
abbrev Rest (S : Finset V) := {i : V // i ∉ S}
abbrev RestE (S : Finset V) := {e : E // G.a e ∉ S ∧ G.b e ∉ S}
def rest (S : Finset V) : Host (Rest S) (G.RestE S) where
  a e := ⟨G.a e.val,e.property.1⟩
  b e := ⟨G.b e.val,e.property.2⟩
  loopless e k := G.loopless e.val (congrArg Subtype.val k)
  simple e f h := by
    apply Subtype.ext; apply G.simple
    have k := congrArg (Set.image (fun i : Rest S => i.val)) h
    simpa [Set.image_insert_eq,Set.image_singleton] using k

variable [Fintype E]
lemma rest_nb (S : Finset V) (i j : Rest S) :
    j ∈ (G.rest S).nb univ i ↔ j.val ∈ G.nb univ i.val := by
  rw [adjacent,adjacent]
  constructor
  · rintro ⟨e,⟨a,b⟩|⟨a,b⟩⟩
    · exact ⟨e.val,Or.inl ⟨congrArg Subtype.val a,congrArg Subtype.val b⟩⟩
    · exact ⟨e.val,Or.inr ⟨congrArg Subtype.val a,congrArg Subtype.val b⟩⟩
  · rintro ⟨e,⟨a,b⟩|⟨a,b⟩⟩
    · exact ⟨⟨e,by rw [a,b];exact ⟨i.property,j.property⟩⟩,
        Or.inl ⟨Subtype.ext a,Subtype.ext b⟩⟩
    · exact ⟨⟨e,by rw [a,b];exact ⟨j.property,i.property⟩⟩,
        Or.inr ⟨Subtype.ext a,Subtype.ext b⟩⟩

variable {A B : Finset V}
lemma closed (h : cell (G.nb univ) A B) {i j : V} (hi : i ∉ A ∪ B)
    (hj : j ∈ G.nb univ i) : j ∉ A ∪ B := by
  have k := G.neigh_symm _ _ _ hj
  intro bad; apply hi; rcases mem_union.mp bad with a|b
  · rw [h.2.2.2.1 j a] at k;exact mem_union_right _ k
  · rw [h.2.2.2.2 j b] at k;exact mem_union_left _ k

lemma rest_covered (h : cell (G.nb univ) A B) (x : Rest (A ∪ B))
    (hx : covered (G.nb univ) x.val) :
    covered ((G.rest (A ∪ B)).nb univ) x := by
  let P (i : V) := i ∉ A ∪ B
  obtain ⟨C,D,hc,m,n,d,r,t⟩ := hx
  have f (i) (k : i ∈ D) : P i := G.closed h x.property (by rw [r _ hc]; exact k)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < D.card by omega)
  have g (i) (k : i ∈ C) : P i := G.closed h (f j hj) (by rw [t _ hj]; exact k)
  refine ⟨C.subtype P,D.subtype P,mem_subtype.mpr hc,?_,?_,?_,?_,?_⟩
  · rw [card_subtype,filter_true_of_mem g,m]
  · rw [card_subtype,filter_true_of_mem f,n]
  · exact disjoint_left.mpr fun _ u v => disjoint_left.mp d (mem_subtype.mp u) (mem_subtype.mp v)
  · intro i k;ext y;rw [rest_nb,mem_subtype,r _ (mem_subtype.mp k)]
  · intro i k;ext y;rw [rest_nb,mem_subtype,t _ (mem_subtype.mp k)]

variable [Fintype V]
lemma order_rest (h : cell (G.nb univ) A B) :
    6 + Fintype.card (Rest (A ∪ B)) = Fintype.card V := by
  have e : (A ∪ B).card = 6 := by rw [card_union_of_disjoint h.2.2.1,h.1,h.2.1]
  have := card_le_univ (A ∪ B)
  unfold Rest;rw [Fintype.card_subtype_compl,Fintype.card_coe];omega

variable [DecidableEq E]
lemma remove_block (h : cell (G.nb univ) A B) :
    G.count = 102 * (G.rest (A ∪ B)).count := by
  let a : Fin 3 ≃ A := (Fintype.equivFinOfCardEq ((Fintype.card_coe A).trans h.1)).symm
  let b : Fin 3 ≃ B := (Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans h.2.1)).symm
  let f : BV ⊕ Rest (A ∪ B) → V := Sum.elim
    (Sum.elim (fun i => (a i).val) (fun i => (b i).val)) Subtype.val
  have sur : Function.Surjective f := by
    intro i
    by_cases t : i ∈ A ∪ B
    · rcases mem_union.mp t with p|p
      · exact ⟨.inl (.inl (a.symm ⟨i,p⟩)),by simp [f]⟩
      · exact ⟨.inl (.inr (b.symm ⟨i,p⟩)),by simp [f]⟩
    · exact ⟨.inr ⟨i,t⟩,rfl⟩
  have sz : Fintype.card (BV ⊕ Rest (A ∪ B)) = Fintype.card V := by
    simpa [BV,B3,Fintype.card_sum] using G.order_rest h
  let v := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨sur,sz⟩)
  rw [← block_count,← count_join]
  symm
  apply count_iso _ _ v
  have ab (i) := disjoint_left.mp h.2.2.1 (a i).property
  have ba (i) := disjoint_left.mp h.2.2.1.symm (b i).property
  have cross (i j : B3) : Sum.inr j ∈ block.nb univ (.inl i) :=
    (block.adjacent ..).mpr ⟨(i,j),Or.inl ⟨rfl,rfl⟩⟩
  have aa (i j : B3) : Sum.inl j ∉ block.nb univ (.inl i) := by simp [adjacent,links,block]
  have bb (i j : B3) : Sum.inr j ∉ block.nb univ (.inr i) := by simp [adjacent,links,block]
  rintro (i|i) (j|j) <;> rw [nb_join]
  · cases i with
    | inl i =>
      cases j with
      | inl j => exact iff_of_false (aa i j) (by change (a j).val ∉ G.nb univ (a i).val
                                                 rw [h.2.2.2.1 _ (a i).property];exact ab j)
      | inr j => exact iff_of_true (cross i j) (by change (b j).val ∈ G.nb univ (a i).val
                                                   rw [h.2.2.2.1 _ (a i).property];exact (b j).property)
    | inr i =>
      cases j with
      | inl j => exact iff_of_true (block.neigh_symm _ _ _ (cross j i)) (by change (a j).val ∈ G.nb univ (b i).val; rw [h.2.2.2.2 _ (b i).property]; exact (a j).property)
      | inr j => exact iff_of_false (bb i j) (by change (b j).val ∉ G.nb univ (b i).val
                                                 rw [h.2.2.2.2 _ (b i).property];exact ba j)
  · apply iff_of_false id;intro p
    apply G.closed h j.property (G.neigh_symm _ _ _ p)
    cases i with
    | inl i => exact mem_union_left _ (a i).property
    | inr i => exact mem_union_right _ (b i).property
  · apply iff_of_false id;intro p
    apply G.closed h i.property p
    cases j with
    | inl j => exact mem_union_left _ (a j).property
    | inr j => exact mem_union_right _ (b j).property
  · exact G.rest_nb (A ∪ B) i j
end Stars.Host
