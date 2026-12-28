module
public import N.Flat

@[expose] public section
noncomputable section
namespace Joint
open Set
open scoped Classical

variable {α : Type} [Finite α] {r : ℕ} {A B H : Set α} {F : Set (Set α)} {a b : α}

theorem Sparse.partner (s : Sparse F r) (t : A.ncard = r) (w : B.ncard = r)
    (g : Good F A) (h : Good F B) (o : b ∉ A) (u : b ∈ B) :
    ∃ a ∈ A, Good F (move A a b) ∧ Good F (move B b a) := by
  by_contra! n
  have p : ∃ a ∈ A, Good F (move B b a) := by
    by_contra! d
    obtain ⟨a,ha⟩ := (ncard_pos).mp (show 0 < A.ncard by rw [t,← w]; exact (ncard_pos).mpr ⟨b,u⟩)
    obtain ⟨J,j,v⟩ := bad.mp (d a ha)
    apply g j
    intro x hx
    obtain ⟨K,k,z⟩ := bad.mp (d x hx)
    have e := s.inside j k (insert_subset_iff.mp v).2 (insert_subset_iff.mp z).2 w
    exact e.symm ▸ (insert_subset_iff.mp z).1
  obtain ⟨a,ha,p⟩ := p
  have q : ¬ Good F (move A a b) := fun f => n a ha f p
  obtain ⟨J,j,v⟩ := bad.mp q
  have d (x) (hx : x ∈ A \ {a}) : ¬ Good F (move B b x) := by
    apply n x hx.1
    by_contra y
    exact hx.2 (s.unique t g o y q)
  by_cases e : (A \ {a}).Nonempty
  · obtain ⟨x,hx⟩ := e
    obtain ⟨K,k,z⟩ := bad.mp (d x hx)
    have f : A \ {a} ⊆ K := by
      intro y hy
      obtain ⟨L,l,v'⟩ := bad.mp (d y hy)
      have eq := s.inside k l (insert_subset_iff.mp z).2 (insert_subset_iff.mp v').2 w
      exact eq.symm ▸ (insert_subset_iff.mp v').1
    have eq := s.inside j k (insert_subset_iff.mp v).2 f t
    subst K
    apply h j
    intro y hy
    by_cases yb : y = b
    · exact yb.symm ▸ (insert_subset_iff.mp v).1
    exact z (Or.inr ⟨hy,yb⟩)
  have e' := not_nonempty_iff_eq_empty.mp e
  have z : (B \ {b}).ncard = 0 := by
    rw [ncard_sdiff_singleton_of_mem u,w,← t,← ncard_sdiff_singleton_of_mem ha,e',ncard_empty]
  apply h j
  intro x hx
  by_cases xb : x = b
  · exact xb.symm ▸ (insert_subset_iff.mp v).1
  exact (notMem_empty x (((ncard_eq_zero).mp z) ▸ (show x ∈ B \ {b} from ⟨hx,xb⟩))).elim

theorem Sparse.donor (s : Sparse F r) (h : H ∈ F) (w : B.ncard = r)
    (v : (B \ H).ncard = 2) (u : b ∈ B \ H) (aH : a ∈ H) (o : a ∉ B) :
    Good F (move B b a) := by
  obtain ⟨x,y,n,e⟩ := ncard_eq_two.mp v
  obtain ⟨z,hz,ne⟩ : ∃ z ∈ B \ H, z ≠ b := by
    rw [e]
    by_cases l : b = x
    · exact ⟨y,by simp,by grind⟩
    exact ⟨x,by simp,Ne.symm l⟩
  intro J j f
  have sub : insert a (B \ (B \ H)) ⊆ H := by simp; grind
  have sub' : insert a (B \ (B \ H)) ⊆ J := by
    apply Subset.trans _ f
    apply insert_subset_insert
    exact fun i hi => ⟨hi.1,fun e' => hi.2 ((mem_singleton_iff.mp e').symm ▸ u)⟩
  have eq := s.shared h j sub sub' (by
    rw [ncard_insert_of_notMem (show a ∉ B \ (B \ H) from fun i => o i.1),
      ncard_sdiff sdiff_subset,w,v]
    omega)
  subst J
  exact hz.2 (f (Or.inr ⟨hz.1,ne⟩))
