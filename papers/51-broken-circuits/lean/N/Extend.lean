module
public import N.Exist

@[expose] public section
noncomputable section
namespace Binary
open Set Module Submodule
open scoped Classical

variable {V : Type} [Fintype V] {M : Matroid V} {o : V → ℕ}

def Avoids (M : Matroid V) (o : V → ℕ) (S : Set V) : Prop :=
  ∀ C, M.IsCircuit C → ∀ x ∈ C, (∀ y ∈ C, o x ≤ o y) → ¬(C \ {x} ⊆ S)

theorem enlarge (u : Set.InjOn o M.E) {S : Set V} (a : S ⊆ M.E) (w : Avoids M o S) :
    ∃ B, FreeBase M o B ∧ S ⊆ B := by
  have i : M.Indep S := by
    by_contra j
    obtain ⟨C,t,h⟩ := (Matroid.dep_iff.mpr ⟨j,a⟩).exists_isCircuit_subset
    obtain ⟨x,hx,b⟩ := Set.exists_min_image C o (Set.toFinite _) h.nonempty
    exact w _ h x hx b (fun _ y => t y.1)
  have e : {B | M.IsBase B ∧ S ⊆ B}.Nonempty := i.exists_isBase_superset
  obtain ⟨B,⟨h,b⟩,l⟩ := Set.exists_min_image _ (score o) (Set.toFinite _) e
  refine ⟨B,⟨h,?_⟩,b⟩
  intro C g y hy low p
  have ey := g.subset_ground hy
  have m : C ⊆ insert y B := by
    intro i hi
    by_cases v : i = y
    · exact Or.inl v
    exact Or.inr (p ⟨hi,v⟩)
  have yb : y ∉ B := fun r => g.not_indep (h.indep.subset (m.trans (insert_subset r Subset.rfl)))
  obtain ⟨z,hz,out⟩ := Set.not_subset.mp (w C g y hy low)
  have zb := p hz
  have zy : z ≠ y := hz.2
  have i : M.Indep (insert y B \ {z}) := by
    rw [← h.indep.mem_fundCircuit_iff (show y ∈ M.closure B by rwa [h.closure_eq]) yb,
      ← g.eq_fundCircuit_of_subset h.indep m]
    exact hz.1
  have r : insert y B \ {z} = insert y (B \ {z}) := by ext j; by_cases q : j=y <;> simp [q,zy.symm]
  rw [r] at i
  have f := l (insert y (B \ {z})) ⟨h.exchange_isBase_of_indep yb i,
    fun j hj => Or.inr ⟨b hj,show j ≠ z from fun e => out (e ▸ hj)⟩⟩
  have m' : B = insert z (B \ {z}) := by ext j; by_cases q : j=z <;> simp [q,zb]
  have r' : score o B = o z + score o (B \ {z}) :=
    (congrArg (score o) m').trans (score_insert o (by simp))
  rw [r',score_insert o (show y ∉ B \ {z} from fun p => yb p.1)] at f
  exact zy (u (g.subset_ground hz.1) ey (le_antisymm (Nat.le_of_add_le_add_right f) (low z hz.1)))

variable [AddCommGroup V] [Module F V]

theorem circuit_sum {C : Set V} (h : (geom V).IsCircuit C) {x : V} (hx : x ∈ C) :
    ∃ f : (C \ {x} : Set V) → F, (∑ y, f y • y.val) = x ∧
      ∃ i j, i ≠ j ∧ f i = 1 ∧ f j = 1 := by
  let Y := C \ {x}
  have a : x ∉ Y := fun e => e.2 rfl
  have b : x ∈ span F Y := by
    by_contra z
    have t := (linearIndepOn_id_insert a).mpr ⟨linear_iff.mp (h.sdiff_singleton_indep hx),z⟩
    have e : insert x Y = C := by ext i; by_cases q : i=x <;> simp [Y,q,hx]
    rw [e] at t
    exact h.not_indep (linear_iff.mpr t)
  obtain ⟨f,s⟩ := mem_span_iff_of_fintype.mp b
  have u : ∃ i, f i = 1 := by
    by_contra! w
    have z (i) := (two_values (f i)).resolve_right (w i)
    exact (show x ≠ 0 from h.subset_ground hx) (by simpa [z] using s.symm)
  obtain ⟨i,t⟩ := u
  refine ⟨f,s,i,?_⟩
  by_contra! l
  have e : i.val = x := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),t,one_smul] at s
    · exact s
    intro j _ r
    have w : f j ≠ 1 := by intro z; exact l j r.symm t z
    rw [(two_values _).resolve_right w,zero_smul]
  exact a (e ▸ i.property)
