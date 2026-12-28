module
public import E.Tail
public import E.Count

@[expose] public section
noncomputable section
namespace Expo
open Finset Function
open scoped Classical
variable {V R : Type} [Fintype V] [DecidableEq V] [CommRing R]
  (W : AddSubgroup R) {r s : ℕ} {C D T U : Finset V} {i j : V} (A : Weights V R)

def cell (r : ℕ) (W : AddSubgroup R) (A : Weights V R) (i : V) (T : Finset V) : R ⧸ W :=
  if i ∈ T then tag W (pm (r+2) A (T.erase i)) else 0

def Clash (r s : ℕ) (W : AddSubgroup R) (D : Finset V) (i j : V) (A : Weights V R) :=
  ∀ T ⊆ D, T.card = s+1 → cell r W A i T = cell r W A j T

theorem clash_bad (hi : i ∈ D) (ne : i ≠ j) (h : Clash r s W D i j A) :
    Bad r s W (D.erase i) (merge i j A) := by
  intro T ht ct
  have a : i ∉ T := fun t => notMem_erase i D (ht t)
  have u := h (insert i T) (insert_subset_iff.mpr ⟨hi,ht.trans (erase_subset _ _)⟩)
    (by rw [card_insert_of_notMem a,ct])
  simp only [cell,mem_insert_self,↓reduceIte,erase_insert a] at u
  by_cases b : j ∈ T
  · have g : (insert i T).erase j = insert i (T.erase j) := by
      ext x
      by_cases e : x = i <;> simp [e,ne]
    rw [ite_eq_left (mem_insert_of_mem b),g] at u
    have t := merge_at i j A (r:=r+1) (show i ∉ T.erase j from fun v => a (mem_of_mem_erase v))
      (notMem_erase j T)
    rw [insert_erase b] at t
    rw [t,← tag_zero,tag_sub,u,sub_self]
  rw [merge_skip i j A b,← tag_zero]
  simpa [Ne.symm ne,b] using u

def slice (r s : ℕ) (W : AddSubgroup R) (C D : Finset V) (A : Weights V R) (i : D) :=
  vec r s W (C ∪ D) A (insert i.val C)

omit [Fintype V] [DecidableEq V] in
theorem away_core (h : Disjoint C D) (i : D) : i.val ∉ C :=
  disjoint_left.mp h.symm i.property

omit [Fintype V] in
theorem extends_core (C D : Finset V) (i : D) : insert i.val C ⊆ C ∪ D :=
  insert_subset_iff.mpr ⟨mem_union_right _ i.property,subset_union_left⟩

omit [Fintype V] in
def place (h : Disjoint C D) (c : C.card = r) (u : T ⊆ D) (w : T.card = s+1) :
    Places r s (C ∪ D) :=
  ⟨C ∪ T,mem_powersetCard.mpr ⟨union_subset_union (Subset.refl _) u,by
    rw [card_union_of_disjoint (Disjoint.mono_right u h),c,w];omega⟩⟩

theorem eval_slice (h : Disjoint C D) (c : C.card = r) (u : T ⊆ D) (w : T.card = s+1)
    (i : D) : slice r s W C D A i (place h c u w) = cell r W A i T := by
  change coef r W A (insert i.val C) (C ∪ T) = _
  have b : insert i.val C ⊆ C ∪ T ↔ i.val ∈ T := by
    rw [insert_subset_iff,and_iff_left subset_union_left,mem_union,or_iff_right (away_core h i)]
  simp only [coef,b,sdiff_insert,union_sdiff_cancel_left (Disjoint.mono_right u h),cell]

theorem slice_clash (h : Disjoint C D) (c : C.card = r) (i j : D)
    (eq : slice r s W C D A i = slice r s W C D A j) :
    Clash r s W D i j A := by
  intro T u w
  rw [← eval_slice W A h c u w i,eq,eval_slice]
