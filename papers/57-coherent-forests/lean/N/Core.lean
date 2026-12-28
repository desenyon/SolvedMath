module
public import N.Duo

@[expose] public section
noncomputable section
namespace Coherent
open Set
open scoped Classical
variable {E V : Type} {X Y D : Set E} {G : Ends E V} {a b c : E} {v : V}

variable {K : Type} {f g : E → K} {x y : E} {P : Set E} {t i j : K} {W : Set V} {n : ℕ}

structure Core (G : Ends E V) (P : Set E) (f : E → K) (t i : K) (y : E) (W : Set V) : Prop where
  diff : t ≠ i
  entry : In G y W
  bothT : ∀ j, j = t ∨ j = i → Tight G 1 (part P f j) W
  total : Tight G 2 (Duo P f t i) W
  drop : ∀ a ∈ occ G (Duo P f t i) W,
    Sparse G 2 (insert y (occ G (Duo P f t i) W \ {a}))

variable [Finite E] [Finite V]

theorem drop_one (h : Sparse G 2 D) (entry : In G y W)
    (m : ∀ U, In G y U → Tight G 2 D U → U ⊆ W → W ⊆ U)
    (r : a ∈ occ G D W) : Sparse G 2 (insert y (occ G D W \ {a})) := by
  by_contra b
  obtain ⟨U,u,t⟩ := blocked (sparse_sub h (sdiff_subset.trans occ_sub)) b
  let R := occ G D W \ {a}
  have w := both u entry
  have j : occ G R U = occ G R (U ∩ W) := by
    refine Subset.antisymm (fun _ l => ⟨l.1,both l.2 l.1.1.2⟩) ?_
    exact fun _ l => ⟨l.1,grow l.2 inter_subset_left⟩
  have s := sparse_sub h (show R ⊆ D from sdiff_subset.trans occ_sub)
  have z := s (U ∩ W) (inside w)
  have n : Tight G 2 R (U ∩ W) := by
    change Tight G 2 R U at t
    unfold Tight at t ⊢
    have e : (U ∩ W).ncard ≤ U.ncard := ncard_le_ncard inter_subset_left
    rw [j] at t
    omega
  have e := tight_of_sub h (show R ⊆ D from sdiff_subset.trans occ_sub) n (inside w)
  have q : Tight G 2 D (U ∩ W) := by unfold Tight; rw [e]; exact n
  have l : a ∈ occ G D (U ∩ W) := ⟨r.1,grow r.2 (m _ w q inter_subset_right)⟩
  rw [e] at l
  exact l.1.2 rfl

theorem wall (d : Good G P x t f) (z : x ∉ P) (u : y ∉ P) (l : t ≠ i)
    (b : ¬Works G P x y K) : ∃ W, Core G P f t i y W := by
  have v : ¬Sparse G 2 (insert y (Duo P f t i)) := fun r => b (finish d z u l r)
  have e : Disjoint (part P f t) (part P f i) :=
    disjoint_left.mpr fun _ a w => l (a.2.symm.trans w.2)
  have k := two (d.1 t) (d.1 i) e
  let S := {W | In G y W ∧ Tight G 2 (Duo P f t i) W}
  obtain ⟨W,⟨p,q⟩,m⟩ := (toFinite S).exists_minimal (blocked k v)
  refine ⟨W,l,p,?_,q,fun _ h => drop_one k p (fun U a w => m (show U ∈ S from ⟨a,w⟩)) h⟩
  intro j r
  have a := forest (d.1 t) (inside p)
  have c := forest (d.1 i) (inside p)
  unfold Tight Duo at q
  rw [addCounts _ _ e] at q
  rcases r with rfl|rfl <;> unfold Tight <;> omega
