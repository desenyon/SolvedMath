import Ramsey.Base
import Mathlib.Analysis.MeanInequalities

/-! The two-center Hall condition, including the centers in each other's neighborhoods. -/
namespace DoubleStar
open Finset
variable {V : Type} [DecidableEq V]

lemma splitLeaves (A B : Finset V) (a : ℕ) (ha : a ≤ A.card) (hb : a ≤ B.card)
    (hu : 2*a ≤ (A ∪ B).card) :
    ∃ S T : Finset V, S ⊆ A ∧ T ⊆ B ∧ S.card = a ∧ T.card = a ∧ Disjoint S T := by
  by_cases H : a ≤ (A \ B).card
  · obtain ⟨S,hS,cS⟩ := exists_subset_card_eq H
    obtain ⟨T,hT,cT⟩ := exists_subset_card_eq hb
    exact ⟨S,T,hS.trans sdiff_subset,hT,cS,cT,Disjoint.mono hS hT sdiff_disjoint⟩
  obtain ⟨S,h,hS,cS⟩ := exists_subsuperset_card_eq sdiff_subset (le_of_not_ge H) ha
  have u : B ∪ S = A ∪ B := by
    ext z; simp only [mem_union]
    constructor
    · rintro (k|k); exact Or.inr k; exact Or.inl (hS k)
    · rintro (k|k)
      · by_cases b : z ∈ B
        · exact Or.inl b
        · exact Or.inr (h (mem_sdiff.mpr ⟨k,b⟩))
      · exact Or.inl k
  have r := card_union_of_disjoint (show Disjoint (B \ S) S from sdiff_disjoint)
  rw [sdiff_union_self_eq_union,u] at r
  obtain ⟨T,hT,cT⟩ := exists_subset_card_eq (show a ≤ (B \ S).card by omega)
  exact ⟨S,T,hS,hT.trans sdiff_subset,cS,cT,disjoint_sdiff.mono_right hT⟩

variable [Fintype V] (G : Coloring V (Fin 3))
def D (x : V) (c : Fin 3) := univ.filter fun z => z ≠ x ∧ G.col x z ≠ c

@[simp] lemma memD {x y : V} {c} : y ∈ D G x c ↔ y ≠ x ∧ G.col x y ≠ c := by simp [D]

def Fails (a : ℕ) :=
  ∀ x y c, x ≠ y → G.col x y ≠ c →
    (D G x c).card ≤ a ∨ (D G y c).card ≤ a ∨ (D G x c ∪ D G y c).card ≤ 2*a+1

theorem criterion (a : ℕ) : ¬Contains G a a ↔ Fails G a := by
  constructor
  · intro h x y c ne hc
    have xy : y ∈ D G x c := (memD G).mpr ⟨ne.symm,hc⟩
    have yx : x ∈ D G y c := (memD G).mpr ⟨ne,by rw [G.symm];exact hc⟩
    by_contra! k
    let A := (D G x c).erase y
    let B := (D G y c).erase x
    have e : D G x c ∪ D G y c ⊆ insert x (insert y (A ∪ B)) := by
      intro z hz; by_cases hx : z = x
      · simp [hx]
      by_cases hy : z = y
      · simp [hy]
      simpa only [A,B,mem_insert,mem_union,mem_erase,ne_eq,hx,hy,not_false_eq_true,true_and,false_or]
        using hz
    have u := (card_le_card e).trans (card_insert_le ..)
    have r := card_insert_le y (A ∪ B)
    obtain ⟨S,T,p,q,cs,ct,dis⟩ := splitLeaves A B a
      (by unfold A;rw [card_erase_of_mem xy];omega)
      (by unfold B;rw [card_erase_of_mem yx];omega) (by omega)
    apply h
    refine ⟨c,x,y,S,T,ne,hc,cs,ct,dis,?_,?_⟩
    · intro z hz; have i := p hz; simp only [A,mem_erase,memD] at i; exact ⟨i.2.1,i.1,i.2.2⟩
    · intro z hz; have i := q hz; simp only [B,mem_erase,memD] at i; exact i
  · rintro h ⟨c,x,y,S,T,ne,hc,cs,ct,dis,p,q⟩
    have xy := h x y c ne hc
    have l : insert y S ⊆ D G x c := by
      intro z hz
      rcases mem_insert.mp hz with rfl|g
      · exact (memD G).mpr ⟨ne.symm,hc⟩
      exact (memD G).mpr ⟨(p z g).1,(p z g).2.2⟩
    have m : insert x T ⊆ D G y c := by
      intro z hz
      rcases mem_insert.mp hz with rfl|g
      · exact (memD G).mpr ⟨ne,by rw [G.symm];exact hc⟩
      exact (memD G).mpr ⟨(q z g).2.1,(q z g).2.2⟩
    have xS : x ∉ S := fun t => (p x t).1 rfl
    have xT : x ∉ T := fun t => (q x t).1 rfl
    have yS : y ∉ S := fun t => (p y t).2.1 rfl
    have yT : y ∉ T := fun t => (q y t).2.1 rfl
    have e := card_le_card l
    have f := card_le_card m
    have u := card_le_card (union_subset_union l m)
    have j : Disjoint (insert y S) (insert x T) := by
      rw [disjoint_left]; intro z hz h
      rcases mem_insert.mp hz with rfl|k
      · simp [ne.symm,yT] at h
      · rcases mem_insert.mp h with rfl|t
        · exact xS k
        · exact disjoint_left.mp dis k t
    rw [card_union_of_disjoint j] at u
    rw [card_insert_of_not_mem yS] at e u
    rw [card_insert_of_not_mem xT] at f u
    omega
end DoubleStar
