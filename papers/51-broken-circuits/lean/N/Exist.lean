module
public import N.Small

@[expose] public section
noncomputable section
namespace Binary
open Set
open scoped Classical

variable {V : Type} [Fintype V] {M : Matroid V} {o : V → ℕ}

def PairwiseIndependent (M : Matroid V) :=
  ∀ x ∈ M.E, ∀ y ∈ M.E, M.Indep {x,y}

def listed (B : Set V) := B.toFinset

def score (o : V → ℕ) (B : Set V) := ∑ x ∈ listed B, o x

theorem score_insert (o : V → ℕ) {B : Set V} {e : V} (h : e ∉ B) :
    score o (insert e B) = o e + score o B := by
  unfold score
  have t : listed (insert e B) = insert e (listed B) := by ext; simp [listed]
  rw [t,Finset.sum_insert (by simpa [listed] using h)]

theorem containing (s : PairwiseIndependent M) (u : Set.InjOn o M.E) {x : V} (a : x ∈ M.E) :
    ∃ B, FreeBase M o B ∧ x ∈ B := by
  have e : {B | M.IsBase B ∧ x ∈ B}.Nonempty := by
    obtain ⟨B,h,r⟩ := (s x a x a).exists_isBase_superset
    exact ⟨B,h,r (by simp)⟩
  obtain ⟨B,⟨h,b⟩,l⟩ := Set.exists_min_image _ (score o) (Set.toFinite _) e
  refine ⟨B,⟨h,?_⟩,b⟩
  intro C g y hy low p
  have ey := g.subset_ground hy
  have m : C ⊆ insert y B := by
    intro i hi
    by_cases v : i = y
    · exact Or.inl v
    exact Or.inr (p ⟨hi,v⟩)
  have yb : y ∉ B := fun w => g.not_indep (h.indep.subset (m.trans (insert_subset w Subset.rfl)))
  have t : ¬ C ⊆ {x,y} := fun w => g.not_indep ((s x a y ey).subset w)
  obtain ⟨z,hz,w⟩ := Set.not_subset.mp t
  have zx : z ≠ x := fun f => w (Or.inl f)
  have zy : z ≠ y := fun f => w (Or.inr f)
  have zb := p (show z ∈ C \ {y} from ⟨hz,zy⟩)
  have i : M.Indep (insert y B \ {z}) := by
    rw [← h.indep.mem_fundCircuit_iff (show y ∈ M.closure B by rwa [h.closure_eq]) yb,
      ← g.eq_fundCircuit_of_subset h.indep m]
    exact hz
  have r : insert y B \ {z} = insert y (B \ {z}) := by
    ext j
    by_cases q : j = y
    · simp [q,zy.symm]
    simp [q]
  rw [r] at i
  have f := l (insert y (B \ {z})) ⟨h.exchange_isBase_of_indep yb i, Or.inr ⟨b,zx.symm⟩⟩
  have m' : B = insert z (B \ {z}) := by ext j; by_cases q : j=z <;> simp [q,zb]
  have r' : score o B = o z + score o (B \ {z}) :=
    (congrArg (score o) m').trans (score_insert o (by simp))
  rw [r',score_insert o (show y ∉ B \ {z} from fun p => yb p.1)] at f
  exact zy (u (g.subset_ground hz) ey (le_antisymm (Nat.le_of_add_le_add_right f) (low z hz)))

def RootedCover (M : Matroid V) (B : Set V) (k : ℕ) :=
  ∃ o : V → ℕ, Set.InjOn o M.E ∧
    (∀ x ∈ B, ∀ y ∈ M.E \ B, o x < o y) ∧
    ∃ A : Fin k → Set V, (∀ i, FreeBase M o (A i)) ∧ Covers M.E A

theorem rooted_exists (s : PairwiseIndependent M) (B : Set V) : ∃ k, RootedCover M B k := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin V
  let o : V → ℕ := fun x => if x ∈ B then (e x).val else n+(e x).val
  have u : Set.InjOn o M.E := by
    intro x _ y _ h
    apply e.injective
    apply Fin.ext
    unfold o at h
    split at h <;> split at h <;> omega
  obtain ⟨k,⟨j⟩⟩ := Finite.exists_equiv_fin M.E
  choose A h g using fun x : M.E => containing s u x.property
  refine ⟨k,o,u,?_,fun i => A (j.symm i),fun _ => h _,?_⟩
  · rintro x hx y ⟨_,hy⟩
    simp only [o,ite_eq_left hx,ite_eq_right hy]
    omega
  intro x hx
  exact ⟨j ⟨x,hx⟩,by simpa only [j.symm_apply_apply] using g ⟨x,hx⟩⟩

omit [Fintype V] in
theorem forget {k : ℕ} {B : Set V} (h : RootedCover M B k) : OrderedCover M k := by
  obtain ⟨o,u,_,a⟩ := h
  exact ⟨o,u,a⟩
