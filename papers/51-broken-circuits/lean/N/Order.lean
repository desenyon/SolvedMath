module
public import N.Basic

@[expose] public section
noncomputable section
namespace Binary
open Set Module Submodule
open scoped Classical

variable {V : Type}

def FreeBase (M : Matroid V) (o : V → ℕ) (B : Set V) :=
  M.IsBase B ∧ ∀ C, M.IsCircuit C → ∀ x ∈ C, (∀ y ∈ C, o x ≤ o y) → ¬(C \ {x} ⊆ B)

def front (M : Matroid V) (o : V → ℕ) (t : ℕ) : Set V :=
  {x | ∃ B, FreeBase M o B ∧ x ∈ B ∧ {y ∈ B | o y < o x}.ncard ≤ t}

variable {M : Matroid V} {o : V → ℕ} {B : Set V} {t : ℕ}

theorem front_sub : front M o t ⊆ M.E := by
  rintro x ⟨U,h,u,_⟩
  exact h.1.subset_ground u

theorem left_count [Finite V] (h : FreeBase M o B) (a : t < B.ncard) :
    t+1 ≤ (B ∩ front M o t).ncard := by
  by_cases g : (B \ front M o t).Nonempty
  · obtain ⟨x,hx,f⟩ := Set.exists_min_image _ o (Set.toFinite _) g
    have e : {y ∈ B | o y < o x} ⊆ B ∩ front M o t := by
      intro y hy
      exact ⟨hy.1,by_contra fun w => hy.2.not_ge (f y ⟨hy.1,w⟩)⟩
    by_contra b
    have q := Set.ncard_le_ncard e
    exact hx.2 ⟨B,h,hx.1,by omega⟩
  have sub : B ⊆ front M o t := fun x hx => by_contra fun y => g ⟨x,hx,y⟩
  rwa [inter_eq_self_of_subset_left sub]

variable [AddCommGroup V] [Module F V] [Finite V]

theorem no_earlier (h : FreeBase (geom V) o B) {x y : V}
    (hy : y ∈ (geom V).E) (e : o y < o x) :
    y ∉ span F {b ∈ B | o x ≤ o b} := by
  intro a
  let S := {b ∈ B | o x ≤ o b}
  have s : S ⊆ B := fun _ w => w.1
  have b : y ∉ S := fun u => e.not_ge u.2
  have D : (geom V).Dep (insert y S) := by
    refine Matroid.dep_iff.mpr ⟨?_,insert_subset hy (s.trans h.1.subset_ground)⟩
    intro p
    exact ((linearIndepOn_id_insert b).mp (linear_iff.mp p)).2 a
  obtain ⟨C,hC,g⟩ := D.exists_isCircuit_subset
  have z : y ∈ C := by
    by_contra k
    apply g.not_indep
    apply h.1.indep.subset
    intro i hi
    rcases hC hi with rfl|u
    · exact (k hi).elim
    exact s u
  apply h.2 C g y z
  · intro i hi
    rcases hC hi with rfl|u
    · exact le_rfl
    exact e.le.trans u.2
  rintro i ⟨hi,r⟩
  exact s ((mem_insert_iff.mp (hC hi)).resolve_left r)

def coords (h : (geom V).IsBase B) : Basis B F V :=
  Basis.mk (linear_iff.mp h.indep).linearIndependent (by
    change ⊤ ≤ span F (range (Subtype.val : B → V))
    rw [Subtype.range_coe,full_span h])

theorem coord_self (h : (geom V).IsBase B) (x : B) :
    (coords h).repr x.val = Finsupp.single x 1 := by
  simpa only [coords,Basis.mk_apply,id_eq] using (coords h).repr_self x

theorem coord_hit (h : FreeBase (geom V) o B) {x y : V}
    (hy : y ∈ (geom V).E) (e : o y < o x) :
    ∃ i : B, o i.val < o x ∧ (coords h.1).repr y i = 1 := by
  by_contra! r
  apply no_earlier h hy e
  let T := {i : B | o x ≤ o i.val}
  have d : y ∈ span F (coords h.1 '' T) := by
    rw [Basis.mem_span_image]
    intro i hi
    by_contra w
    have a := Finsupp.mem_support_iff.mp (show i ∈ ((coords h.1).repr y).support from hi)
    exact r i (lt_of_not_ge w) ((two_values _).resolve_left a)
  apply span_mono _ d
  rintro _ ⟨i,hi,rfl⟩
  simp only [coords,Basis.mk_apply,id_eq]
  exact ⟨i.property,hi⟩
