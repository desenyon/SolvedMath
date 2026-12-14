import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-! A t-coloring is symmetric. Its diagonal values are ignored by embeddings.
A double star has centers x,y and disjoint sets of a,b leaves, all distinct. -/
namespace DoubleStar
open Finset
variable {V C : Type}

structure Coloring (V C : Type) where
  col : V → V → C
  symm : ∀ i j, col i j = col j i

def Contains (G : Coloring V C) (a b : ℕ) :=
  ∃ (c : C) (x y : V) (S T : Finset V),
    x ≠ y ∧ G.col x y ≠ c ∧ S.card = a ∧ T.card = b ∧ Disjoint S T ∧
    (∀ z ∈ S, z ≠ x ∧ z ≠ y ∧ G.col x z ≠ c) ∧
    (∀ z ∈ T, z ≠ x ∧ z ≠ y ∧ G.col y z ≠ c)

def Common (G : Coloring V C) (x y : V) (c : C) (z : V) :=
  z ≠ x ∧ z ≠ y ∧ G.col x z = c ∧ G.col y z = c

/-- For a center pair missing c, produce m distinct common c-neighbors.
Include equal base vertices to allow pairs of different clones. -/
def Frame (G : Coloring V C) (m : ℕ) :=
  ∀ x y c, x = y ∨ G.col x y ≠ c →
    ∃ f : Fin m → V, Function.Injective f ∧ ∀ i, Common G x y c (f i)

def blow (G : Coloring V C) (r : ℕ) : Coloring (V × Fin r) C where
  col x y := G.col x.1 y.1
  symm x y := G.symm x.1 y.1

/-- A witness on n vertices says the Ramsey number exceeds n. -/
def Bad (t a b n : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : Coloring V (Fin t)), Fintype.card V = n ∧ ¬ Contains G a b

lemma obstruction [Fintype V] {W : Type} [Fintype W] (G : Coloring V C) (a b : ℕ)
    (large : Fintype.card V < a+b+2+Fintype.card W)
    (fans : ∀ x y c, x ≠ y → G.col x y ≠ c →
      ∃ f : W → V, Function.Injective f ∧ ∀ i, Common G x y c (f i)) :
    ¬ Contains G a b := by
  classical
  rintro ⟨c,x,y,S,T,hxy,hc,rfl,rfl,dis,hS,hT⟩
  obtain ⟨f,hf,hw⟩ := fans x y c hxy hc
  let R : Finset V := univ.image f
  have sz : R.card = Fintype.card W := by simp [R,card_image_of_injective _ hf]
  have valid (z) (h : z ∈ R) : Common G x y c z := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact hw i
  have d : Disjoint (S ∪ T) R := by
    apply disjoint_left.mpr
    intro z h hz
    rcases mem_union.mp h with a|b
    · exact (hS z a).2.2 (valid z hz).2.2.1
    · exact (hT z b).2.2 (valid z hz).2.2.2
  have dx : x ∉ S ∪ T ∪ R := by
    simp only [mem_union, not_or]
    exact ⟨⟨fun h => (hS x h).1 rfl,fun h => (hT x h).1 rfl⟩,fun h => (valid x h).1 rfl⟩
  have dy : y ∉ S ∪ T ∪ R := by
    simp only [mem_union, not_or]
    exact ⟨⟨fun h => (hS y h).2.1 rfl,fun h => (hT y h).2.1 rfl⟩,fun h => (valid y h).2.1 rfl⟩
  have total := card_le_univ (insert x (insert y (S ∪ T ∪ R)))
  rw [card_insert_of_not_mem (by rw [mem_insert,not_or]; exact ⟨hxy,dx⟩),card_insert_of_not_mem dy,card_union_of_disjoint d,
    card_union_of_disjoint dis,sz] at total
  omega

theorem frame_bound [Fintype V] {t m : ℕ} (G : Coloring V (Fin t)) (h : Frame G m)
    (r a b : ℕ) (large : Fintype.card V * r < a+b+2+m*r) :
    Bad t a b (Fintype.card V*r) := by
  refine ⟨_,inferInstance,blow G r,by simp,?_⟩
  apply obstruction (W:=Fin m × Fin r) _ _ _ (by simpa using large)
  rintro ⟨x,u⟩ ⟨y,v⟩ c _ hc
  obtain ⟨f,hf,hw⟩ := h x y c (Or.inr hc)
  refine ⟨fun p => (f p.1,p.2),?_,?_⟩
  · intro i j e
    exact Prod.ext (hf (Prod.mk.inj e).1) (Prod.mk.inj e).2
  · intro i; obtain ⟨p,q,s,t⟩ := hw i.1
    exact ⟨fun e => p (Prod.mk.inj e).1,fun e => q (Prod.mk.inj e).1,s,t⟩
end DoubleStar
