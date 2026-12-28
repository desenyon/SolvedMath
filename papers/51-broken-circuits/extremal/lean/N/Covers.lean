module
public import N.Affine

@[expose] public section
noncomputable section
namespace Gap
open Module Set Submodule
open scoped Classical

variable {V : Type}

def FreeBase (M : Matroid V) (o : V → ℕ) (B : Set V) :=
  M.IsBase B ∧ ∀ C, M.IsCircuit C → ∀ x ∈ C, (∀ y ∈ C, o x ≤ o y) → ¬(C \ {x} ⊆ B)

def Covers (S : Set V) (A : Fin k → Set V) := ∀ x ∈ S, ∃ i, x ∈ A i

def OrderedCover (M : Matroid V) (k : ℕ) :=
  ∃ o : V → ℕ, Set.InjOn o M.E ∧ ∃ A : Fin k → Set V,
    (∀ i, FreeBase M o (A i)) ∧ Covers M.E A

def Density {V : Type} (M : Matroid V) (p : ℕ) :=
  ∀ S ⊆ M.E, 2 ≤ (M.eRk S).toNat → S.ncard ≤ 1+p*((M.eRk S).toNat-1)

def Layers (M : Matroid V) (S : Set V) (k : ℕ) :=
  ∃ A : Fin k → Set V, (∀ i, M.Indep (A i)) ∧ Covers S A

variable [Fintype V] {M : Matroid V} {o : V → ℕ}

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

omit [Fintype V] in
theorem forget {k : ℕ} {B : Set V} (h : RootedCover M B k) : OrderedCover M k := by
  obtain ⟨o,u,_,a⟩ := h
  exact ⟨o,u,a⟩
