module

public import Weight.Order

@[expose] public section
noncomputable section
namespace Weight
open Finset
variable {G I : Type} [DecidableEq G] {k : G → ℕ} {d h : ℕ}

def Link (C : I → Stage k d h) (r : I → ℕ) (i : I) (s t : Finset G) : Prop :=
  Disjoint s t ∧ ∀ j, r i ≤ r j → ∀ u, (C j).Own u → u ⊆ s ∪ t → u = s ∨ u = t

structure Design (C : I → Stage k d h) (r : I → ℕ) : Prop where
  unique : ∀ i j s, (C i).Own s → (C j).Own s → i = j
  start : ∀ i, Link C r i (C i).w.support (C i).a.support
  forward : ∀ i, Link C r i (C i).a.support (C i).b.support
  back : ∀ i, Link C r i (C i).b.support (C i).a.support
  next : ∀ i j, i ≠ j → ∀ s, (C i).Own s → Link C r i s (C j).w.support

namespace Design
variable {C : I → Stage k d h} {r : I → ℕ}

def seq (C : I → Stage k d h) (l : List (Freq d h)) (m : List I) :=
  m.flatMap (fun i => (C i).line l)

def Edge (C : I → Stage k d h) (r : I → ℕ) (s t : Finset G) :=
  ∃ i, (C i).Own s ∧ Link C r i s t

theorem chain (H : Design C r) (l : List (Freq d h)) {m : List I} (hm : m.Nodup) :
    (seq C l m).IsChain (fun p t => Edge C r (groups p) (groups t)) := by
  induction m with
  | nil => simp [seq]
  | cons i m ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hm
    rw [seq,List.flatMap_cons]
    refine List.IsChain.append ?_ (ih ht) ?_
    · exact (C i).chain (Edge C r) ⟨i,Or.inl rfl,H.start i⟩
        ⟨i,Or.inr (Or.inl rfl),H.forward i⟩ ⟨i,Or.inr (Or.inr rfl),H.back i⟩ l
    intro x hx y hy
    have ho := ((C i).member (List.mem_of_mem_getLast? hx)).2
    cases m with
    | nil => simp at hy
    | cons j m =>
      have hne : i ≠ j := by rintro rfl; exact hn List.mem_cons_self
      simp [Stage.line] at hy
      subst y
      rw [Block.groups_pack]
      exact ⟨i,ho,H.next i j hne _ ho⟩

def Follows (C : I → Stage k d h) (r : I → ℕ) (p t : Mode k) :=
  ¬Below t p ∧ ∃ i j, (C i).Own (groups p) ∧ (C j).Own (groups t) ∧ r i ≤ r j

theorem ordering (H : Design C r) {l : List (Freq d h)} {m : List I}
    (hl : l.Pairwise (fun x y => x ≠ y ∧ mass x ≤ mass y))
    (hm : m.Pairwise (fun i j => i ≠ j ∧ r i ≤ r j)) :
    (seq C l m).Pairwise (Follows C r) := by
  rw [seq,List.pairwise_flatMap]
  constructor
  · intro i _
    apply ((C i).order hl).imp_of_mem
    intro p t hp ht hpt
    exact ⟨hpt,i,i,((C i).member hp).2,((C i).member ht).2,le_rfl⟩
  · apply hm.imp
    intro i j hij p hp t ht
    have hi := ((C i).member hp).2
    have hj := ((C j).member ht).2
    refine ⟨?_,i,j,hi,hj,hij.2⟩
    intro h
    exact hij.1 (H.unique i j _ hi (h.1 ▸ hj))

theorem good (H : Design C r) {l : List (Freq d h)} {m : List I}
    (hl : l.Pairwise (fun x y => x ≠ y ∧ mass x ≤ mass y))
    (hm : m.Pairwise (fun i j => i ≠ j ∧ r i ≤ r j)) :
    Good d (seq C l m) := by
  have ho := H.ordering hl hm
  have he := H.chain l (show m.Nodup from hm.imp (fun h => h.1))
  refine ⟨?_,ho.imp (fun h => h.1),?_⟩
  · intro p hp
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hp
    exact ((C i).member hi).1
  intro a p t b h
  rw [h] at he ho
  obtain ⟨i,hi,hlink⟩ := (List.isChain_cons_cons.mp (List.isChain_append.mp he).2.1).1
  refine ⟨hlink.1,?_⟩
  intro u hu hs
  have hpu := (List.pairwise_cons.mp (List.pairwise_append.mp ho).2.1).1 u
    (List.mem_cons_of_mem _ hu)
  obtain ⟨i',j,hi',hj,hr⟩ := hpu.2
  obtain rfl := H.unique i i' _ hi hi'
  exact hlink.2 _ hr _ hj hs

theorem saturated {l : List (Freq d h)} (hl : ∀ a, a ∈ l) (m : List I) :
    Saturated (seq C l m) := by
  intro u hu t he ht
  obtain ⟨i,hi,hu⟩ := List.mem_flatMap.mp hu
  exact List.mem_flatMap.mpr ⟨i,hi,(C i).cover hl ht (he.symm ▸ ((C i).member hu).2)⟩

end Design
end Weight
