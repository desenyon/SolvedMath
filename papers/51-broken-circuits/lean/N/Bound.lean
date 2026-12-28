module
public import N.Front

@[expose] public section
noncomputable section
namespace Binary
open Module Set
open scoped Classical

variable {V : Type} {k d t : ℕ}

def Covers (S : Set V) (A : Fin k → Set V) := ∀ x ∈ S, ∃ i, x ∈ A i

def OrderedCover (M : Matroid V) (k : ℕ) :=
  ∃ o : V → ℕ, Set.InjOn o M.E ∧ ∃ A : Fin k → Set V,
    (∀ i, FreeBase M o (A i)) ∧ Covers M.E A

theorem plain_count [Finite V] (S : Set V) {A : Fin k → Set V} (h : Covers S A)
    {a : ℕ} (g : ∀ i, (A i).ncard ≤ a) : S.ncard ≤ k*a := by
  induction k generalizing S with
  | zero =>
    have q : S ⊆ (∅ : Set V) := by
      intro x hx
      obtain ⟨i,_⟩ := h x hx
      exact Fin.elim0 i
    simpa using Set.ncard_le_ncard q
  | succ k ih =>
    have f : Covers (S \ A 0) (fun i : Fin k => A i.succ) := by
      rintro x ⟨hx,hy⟩
      obtain ⟨i,u⟩ := h x hx
      cases i using Fin.cases with
      | zero => exact (hy u).elim
      | succ j => exact ⟨j,u⟩
    have b : S ⊆ (S \ A 0) ∪ A 0 := by
      intro x hx
      by_cases e : x ∈ A 0
      · exact Or.inr e
      exact Or.inl ⟨hx,e⟩
    rw [Nat.succ_mul]
    exact (Set.ncard_le_ncard b).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add (ih _ f fun i => g i.succ) (g 0)))

theorem cover_count [Finite V] (S H : Set V) {A : Fin k → Set V} (h : Covers S A)
    {a : ℕ} (g : ∀ i, (A i \ H).ncard ≤ a) : S.ncard ≤ H.ncard + k*a := by
  have f : Covers (S \ H) (fun i => A i \ H) := by
    rintro x ⟨hx,hy⟩
    obtain ⟨i,u⟩ := h x hx
    exact ⟨i,u,hy⟩
  have b : S ⊆ H ∪ (S \ H) := fun x hx => or_iff_not_imp_left.mpr fun n => ⟨hx,n⟩
  exact (Set.ncard_le_ncard b).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add_left (plain_count _ f g) _))

theorem size_bound (h : OrderedCover (geom (Space d)) k) (l : t < d) :
    2^d ≤ 1 + (smallSets d t).card + k*(d-(t+1)) := by
  obtain ⟨o,ord,A,g,u⟩ := h
  have a (i : Fin k) : (A i \ front (geom (Space d)) o t).ncard ≤ d-(t+1) := by
    have f := (full_card (g i).1).trans (dimension d)
    have w := left_count (g i) (show t < (A i).ncard by omega)
    have b := Set.ncard_sdiff_add_ncard_of_subset (inter_subset_left (s:=A i)
      (t:=front (geom (Space d)) o t))
    rw [Set.sdiff_self_inter] at b
    omega
  have b := cover_count _ _ u a
  have z := front_size (t:=t) ord
  have p := point_count (Space d)
  rw [dimension] at p
  omega
