import Frontiers.Block
import Stars.Component
/-! Count invariance under isomorphism and removal of a complete component. -/
noncomputable section
namespace Four
open Finset
variable {V : Type} [DecidableEq V]



def cell (N : V → Finset V) (A B : Finset V) : Prop :=
  A.card = 5 ∧ B.card = 5 ∧ Disjoint A B ∧ (∀ i ∈ A, N i = B) ∧ (∀ i ∈ B, N i = A)
def covered (N : V → Finset V) (i : V) : Prop :=
  ∃ A B, i ∈ A ∧ cell N A B

end Four

namespace Stars.Host
open Finset
variable {V E U D : Type} (G : Host V E) (H : Host U D)
variable [Fintype E] [DecidableEq V]
variable [Fintype D] [DecidableEq U] (v : V ≃ U)
variable [Fintype V] [Fintype U] [DecidableEq E] [DecidableEq D]
theorem count_iso4 (h : ∀ i j, j ∈ G.nb univ i ↔ v j ∈ H.nb univ (v i)) :
    G.count4 = H.count4 := by
  obtain ⟨f,hf⟩ := G.edge_equiv H v h
  let e := Equiv.arrowCongr f (Equiv.refl Bool)
  have eq (x : E → Bool) (i : V) (c : Bool) :
      ((G.inc univ i).filter fun a => x a = c).card =
      ((H.inc univ (v i)).filter fun b => e x b = c).card := by
    have same (a : E) : a ∈ ((G.inc univ i).filter fun a => x a = c) ↔
        f a ∈ ((H.inc univ (v i)).filter fun b => e x b = c) := by
      have ec : e x (f a) = x a := by simp [e]
      rcases hf a with ⟨r,t⟩|⟨r,t⟩ <;> simp [inc,ec,r,t,or_comm]
    refine card_bij (fun a _ => f a) (fun a ha => (same _).mp ha)
      (fun _ _ _ _ k => f.injective k) ?_
    intro b hb; obtain ⟨a,rfl⟩ := f.surjective b
    exact ⟨a,(same a).mpr hb,rfl⟩
  have valid_eq (x : E → Bool) : G.valid4 univ x ↔ H.valid4 univ (e x) := by
    simp only [valid4,mem_univ,forall_true_left,good4,eq]
    constructor
    · intro q i; obtain ⟨j,rfl⟩ := v.surjective i; exact q j
    · intro q i; exact q (v i)
  unfold count4
  refine card_bij (fun x _ => e x)
    (fun x k => mem_filter.mpr ⟨mem_univ _,(valid_eq x).mp (mem_filter.mp k).2⟩)
    (fun _ _ _ _ k => e.injective k) ?_
  intro y hy;obtain ⟨x,rfl⟩ := e.surjective y
  exact ⟨x,mem_filter.mpr ⟨mem_univ _,(valid_eq x).mpr (mem_filter.mp hy).2⟩,rfl⟩
end Stars.Host
namespace Stars.Host
open Finset
variable {V E : Type} [DecidableEq V] (G : Host V E) [Fintype E]
variable {A B : Finset V}
lemma closed4 (h : Four.cell (G.nb univ) A B) {i j : V} (hi : i ∉ A ∪ B)
    (hj : j ∈ G.nb univ i) : j ∉ A ∪ B := by
  have k := G.neigh_symm _ _ _ hj
  intro bad; apply hi; rcases mem_union.mp bad with a|b
  · rw [h.2.2.2.1 j a] at k;exact mem_union_right _ k
  · rw [h.2.2.2.2 j b] at k;exact mem_union_left _ k

lemma rest_covered4 (h : Four.cell (G.nb univ) A B) (x : Rest (A ∪ B))
    (hx : Four.covered (G.nb univ) x.val) :
    Four.covered ((G.rest (A ∪ B)).nb univ) x := by
  let P (i : V) := i ∉ A ∪ B
  obtain ⟨C,D,hc,m,n,d,r,t⟩ := hx
  have f (i) (k : i ∈ D) : P i := G.closed4 h x.property (by rw [r _ hc]; exact k)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < D.card by omega)
  have g (i) (k : i ∈ C) : P i := G.closed4 h (f j hj) (by rw [t _ hj]; exact k)
  refine ⟨C.subtype P,D.subtype P,mem_subtype.mpr hc,?_,?_,?_,?_,?_⟩
  · rw [card_subtype,filter_true_of_mem g,m]
  · rw [card_subtype,filter_true_of_mem f,n]
  · exact disjoint_left.mpr fun _ u v => disjoint_left.mp d (mem_subtype.mp u) (mem_subtype.mp v)
  · intro i k;ext y;rw [rest_nb,mem_subtype,r _ (mem_subtype.mp k)]
  · intro i k;ext y;rw [rest_nb,mem_subtype,t _ (mem_subtype.mp k)]

variable [Fintype V]
lemma order_rest4 (h : Four.cell (G.nb univ) A B) :
    10 + Fintype.card (Rest (A ∪ B)) = Fintype.card V := by
  have e : (A ∪ B).card = 10 := by rw [card_union_of_disjoint h.2.2.1,h.1,h.2.1]
  have := card_le_univ (A ∪ B)
  unfold Rest;rw [Fintype.card_subtype_compl,Fintype.card_coe];omega

variable [DecidableEq E]
lemma remove_block4 (h : Four.cell (G.nb univ) A B) :
    G.count4 = 384080 * (G.rest (A ∪ B)).count4 := by
  let a : Fin 5 ≃ A := (Fintype.equivFinOfCardEq ((Fintype.card_coe A).trans h.1)).symm
  let b : Fin 5 ≃ B := (Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans h.2.1)).symm
  let f : Four.BV5 ⊕ Rest (A ∪ B) → V := Sum.elim
    (Sum.elim (fun i => (a i).val) (fun i => (b i).val)) Subtype.val
  have sur : Function.Surjective f := by
    intro i
    by_cases t : i ∈ A ∪ B
    · rcases mem_union.mp t with p|p
      · exact ⟨.inl (.inl (a.symm ⟨i,p⟩)),by simp [f]⟩
      · exact ⟨.inl (.inr (b.symm ⟨i,p⟩)),by simp [f]⟩
    · exact ⟨.inr ⟨i,t⟩,rfl⟩
  have sz : Fintype.card (Four.BV5 ⊕ Rest (A ∪ B)) = Fintype.card V := by
    simpa [Four.BV5,Four.B5,Fintype.card_sum] using G.order_rest4 h
  let v := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨sur,sz⟩)
  rw [count4_eq,count4_eq,← Four.block_count,← Palette.multiply,← count4_eq,← count4_eq]
  symm
  apply count_iso4 _ _ v
  have ab (i) := disjoint_left.mp h.2.2.1 (a i).property
  have ba (i) := disjoint_left.mp h.2.2.1.symm (b i).property
  have cross (i j : Four.B5) : Sum.inr j ∈ Four.block.nb univ (.inl i) :=
    (Four.block.adjacent ..).mpr ⟨(i,j),Or.inl ⟨rfl,rfl⟩⟩
  have aa (i j : Four.B5) : Sum.inl j ∉ Four.block.nb univ (.inl i) := by simp [adjacent,links,Four.block]
  have bb (i j : Four.B5) : Sum.inr j ∉ Four.block.nb univ (.inr i) := by simp [adjacent,links,Four.block]
  rintro (i|i) (j|j) <;> rw [nb_join]
  · cases i with
    | inl i =>
      cases j with
      | inl j => exact iff_of_false (aa i j) (by change (a j).val ∉ G.nb univ (a i).val; rw [h.2.2.2.1 _ (a i).property];exact ab j)
      | inr j => exact iff_of_true (cross i j) (by change (b j).val ∈ G.nb univ (a i).val; rw [h.2.2.2.1 _ (a i).property];exact (b j).property)
    | inr i =>
      cases j with
      | inl j => exact iff_of_true (Four.block.neigh_symm _ _ _ (cross j i)) (by change (a j).val ∈ G.nb univ (b i).val; rw [h.2.2.2.2 _ (b i).property]; exact (a j).property)
      | inr j => exact iff_of_false (bb i j) (by change (b j).val ∉ G.nb univ (b i).val; rw [h.2.2.2.2 _ (b i).property];exact ba j)
  · apply iff_of_false id;intro p
    apply G.closed4 h j.property (G.neigh_symm _ _ _ p)
    cases i with
    | inl i => exact mem_union_left _ (a i).property
    | inr i => exact mem_union_right _ (b i).property
  · apply iff_of_false id;intro p
    apply G.closed4 h i.property p
    cases j with
    | inl j => exact mem_union_left _ (a j).property
    | inr j => exact mem_union_right _ (b j).property
  · exact G.rest_nb (A ∪ B) i j
lemma all_blocks4 (n : ℕ) (sz : Fintype.card V = n) (h : ∀ i, Four.covered (G.nb univ) i) :
    G.count4^10 = 384080^n := by
  induction n using Nat.strong_induction_on generalizing V E with
  | h n ih =>
    rcases isEmpty_or_nonempty V with emptyV|existsV
    · haveI : IsEmpty E := ⟨fun e => isEmptyElim (G.a e)⟩
      have c : G.count4 = 1 := by
        have full : univ.filter (G.valid4 univ) = univ := by
          ext x;simp [valid4]
        rw [count4,full,card_univ,Fintype.card_fun,(Fintype.card_eq_zero_iff.mpr (inferInstance : IsEmpty E)),pow_zero]
      simp [c,← sz]
    · obtain ⟨i⟩ := existsV
      obtain ⟨A,B,_,m⟩ := h i
      have order := (G.order_rest4 m).trans sz
      let H := G.rest (A ∪ B)
      have u : ∀ j, Four.covered (H.nb univ) j := fun j => G.rest_covered4 m j (h _)
      have k := ih (Fintype.card (Rest (A ∪ B))) (by omega) H rfl u
      rw [G.remove_block4 m,mul_pow,k,← pow_add,order]

end Stars.Host
