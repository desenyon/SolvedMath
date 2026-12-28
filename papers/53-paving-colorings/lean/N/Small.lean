module
public import N.Board

@[expose] public section
noncomputable section
namespace Joint
open Set
open scoped Classical

variable {α : Type} {M : Matroid α} {S H J : Set α} {k r : ℕ}

def Low (M : Matroid α) (r : ℕ) (H : Set α) : Prop :=
  ∀ ⦃I⦄, I ⊆ H → M.Indep I → I.ncard < r

def walls (M : Matroid α) (r : ℕ) (S : Set α) : Set (Set α) :=
  {H | H ⊆ S ∧ Low M r H ∧ ∀ J, H ⊆ J → J ⊆ S → Low M r J → J = H}

def Small (M : Matroid α) (r : ℕ) (S : Set α) : Prop :=
  ∀ ⦃I⦄, I ⊆ S → I.ncard < r → M.Indep I

variable [Finite α]

theorem merge (pos : 0 < r) (u : Small M r S)
    (h : H ∈ walls M r S) (j : J ∈ walls M r S)
    (l : r ≤ (H ∩ J).ncard + 1) : Low M r (H ∪ J) := by
  obtain ⟨T,s,t⟩ := exists_subset_card_eq (s := H ∩ J) (n := r-1) (by omega)
  have a := u (s.trans (inter_subset_left.trans h.1)) (by omega)
  intro I e m
  by_contra! n
  obtain ⟨x,hx,b⟩ := a.augment m (by
    rw [← (toFinite T).cast_ncard_eq,← (toFinite I).cast_ncard_eq]
    exact_mod_cast (show T.ncard < I.ncard by omega))
  have p : (insert x T).ncard = r := by rw [ncard_insert_of_notMem hx.2,t]; omega
  rcases e hx.1 with y|y
  · have := h.2.1 (insert_subset_iff.mpr ⟨y,s.trans inter_subset_left⟩) b
    omega
  have := j.2.1 (insert_subset_iff.mpr ⟨y,s.trans inter_subset_right⟩) b
  omega

theorem separated (pos : 0 < r) (u : Small M r S) : Sparse (walls M r S) r := by
  intro H h J j l
  have m := merge pos u h j l
  have z := union_subset h.1 j.1
  exact (h.2.2 _ subset_union_left z m).symm.trans (j.2.2 _ subset_union_right z m)

theorem wall_of_dep (i : H ⊆ S) (t : H.ncard ≤ r) (n : ¬M.Indep H) :
    ∃ J ∈ walls M r S, H ⊆ J := by
  have lo : Low M r H := by
    intro I u m
    by_contra! h
    exact n (eq_of_subset_of_ncard_le u (t.trans h) ▸ m)
  obtain ⟨J,⟨sub,j,a⟩,p⟩ := exists_max_image {J | H ⊆ J ∧ J ⊆ S ∧ Low M r J}
    Set.ncard (toFinite _) ⟨H,Subset.rfl,i,lo⟩
  exact ⟨J,⟨j,a,fun K f g b =>
    (eq_of_subset_of_ncard_le f (p K ⟨sub.trans f,g,b⟩)).symm⟩,sub⟩

omit [Finite α] in
theorem union_bound {ι : Type} (A : ι → Set α) (h : ∀ i, (A i).ncard ≤ r)
    (D : Finset ι) : (⋃ i ∈ D, A i).ncard ≤ D.card * r := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D x ih =>
    simp only [Finset.set_biUnion_insert,Finset.card_insert_of_notMem x,Nat.add_mul,one_mul]
    have := ncard_union_le (A i) (⋃ j ∈ D, A j)
    have := h i
    omega

def Proper (M : Matroid α) (S : Set α) (c : α → Fin k) :=
  ∀ i, M.Indep {x ∈ S | c x = i}

theorem limit (c : α → Fin k) (h : Proper M S c)
    (u : ∀ ⦃I⦄, I ⊆ S → M.Indep I → I.ncard ≤ r) : S.ncard ≤ k*r := by
  let A (i) := {x ∈ S | c x = i}
  have v := union_bound A (r := r) (fun i => u (fun _ a => a.1) (h i)) Finset.univ
  have sub : S ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin k)), A i := by
    intro x hx
    exact mem_iUnion₂.mpr ⟨c x,Finset.mem_univ _,hx,rfl⟩
  simpa using (ncard_le_ncard sub).trans v
