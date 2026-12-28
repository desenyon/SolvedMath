module
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
noncomputable section
namespace Binary
open Module Set Submodule
open scoped Classical

abbrev F := ZMod 2
abbrev Space (d : ℕ) := Fin d → F

variable {V : Type} [AddCommGroup V] [Module F V] [Finite V] {S T : Set V}

theorem dim_span (h : LinearIndepOn F id S) : finrank F (span F S) = S.ncard := by
  let := Fintype.ofFinite S
  rw [finrank_span_set_eq_card h]
  rw [Set.toFinset_card,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]

theorem aug (h : LinearIndepOn F id S) (g : LinearIndepOn F id T) (l : S.ncard < T.ncard) :
    ∃ x ∈ T, x ∉ S ∧ LinearIndepOn F id (insert x S) := by
  by_cases u : T ⊆ span F S
  · have e : span F T ≤ span F S := span_le.mpr u
    rw [← dim_span h,← dim_span g] at l
    exact (not_lt_of_ge (Submodule.finrank_mono e) l).elim
  obtain ⟨x,hx,z⟩ := Set.not_subset.mp u
  have b : x ∉ S := fun a => z (subset_span a)
  exact ⟨x,hx,b,(linearIndepOn_id_insert b).mpr ⟨h,z⟩⟩

def points (V : Type) [Zero V] := {x : V | x ≠ 0}

def geom (V : Type) [AddCommGroup V] [Module F V] [Finite V] : Matroid V :=
  (IndepMatroid.ofFinite (Set.toFinite (points V)) (LinearIndepOn F id)
    (linearIndepOn_empty _ _) (fun _ _ h u => h.mono u) (fun _ _ => aug)
    (fun _ h _ x => h.ne_zero x)).matroid

theorem ground (V : Type) [AddCommGroup V] [Module F V] [Finite V] :
    (geom V).E = points V := rfl

theorem linear_iff : (geom V).Indep S ↔ LinearIndepOn F id S := by
  unfold geom
  exact IndepMatroid.matroid_indep_iff

theorem two_values (x : F) : x = 0 ∨ x = 1 := by
  revert x
  decide

theorem simple {x y : V} (hx : x ∈ (geom V).E) (hy : y ∈ (geom V).E) :
    (geom V).Indep {x,y} := by
  change x ≠ 0 at hx
  change y ≠ 0 at hy
  apply linear_iff.mpr
  rw [linearIndepOn_id_insert_iff]
  constructor
  · exact (linearIndepOn_singleton_iff (R:=F) (v:=id) (i:=y)).mpr hy
  intro h
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp h
  rcases two_values a with rfl|rfl
  · simp at hx
  simp

theorem basis_span (h : (geom V).IsBasis S T) : span F T = span F S := by
  refine le_antisymm (span_le.mpr ?_) (span_mono h.subset)
  intro x hx
  by_contra a
  have e : x ∉ S := fun b => a (subset_span b)
  exact e (h.mem_of_insert_indep hx (linear_iff.mpr
    ((linearIndepOn_id_insert e).mpr ⟨linear_iff.mp h.indep,a⟩)))

theorem rank_eq (s : S ⊆ (geom V).E) :
    ((geom V).eRk S).toNat = finrank F (span F S) := by
  obtain ⟨I,h⟩ := (geom V).exists_isBasis S s
  rw [h.eRk_eq_encard,basis_span h,dim_span (linear_iff.mp h.indep)]
  rfl

theorem span_ground (V : Type) [AddCommGroup V] [Module F V] [Finite V] :
    span F (geom V).E = ⊤ := by
  apply top_unique
  intro x _
  by_cases a : x = 0
  · rw [a]; exact zero_mem _
  exact subset_span (show x ∈ (geom V).E from a)

theorem full_span (h : (geom V).IsBase S) : span F S = ⊤ :=
  (basis_span h.isBasis_ground).symm.trans (span_ground V)

theorem full_card (h : (geom V).IsBase S) : S.ncard = finrank F V := by
  rw [← dim_span (linear_iff.mp h.indep),full_span h,finrank_top]

theorem dimension (d : ℕ) : finrank F (Space d) = d := by simp [Space]

theorem binary_card (V : Type) [AddCommGroup V] [Module F V] [Finite V] :
    Nat.card V = 2^finrank F V := by
  rw [Nat.card_congr (Module.finBasis F V).equivFun.toEquiv]
  rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card,ZMod.card]

theorem subset_size (h : S ⊆ (geom V).E) :
    S.ncard + 1 ≤ 2^((geom V).eRk S).toNat := by
  have e : (0:V) ∉ S := fun a => h a rfl
  have u : insert (0:V) S ⊆ (span F S : Set V) := insert_subset (zero_mem _) subset_span
  rw [rank_eq h,← binary_card,← Set.ncard_insert_of_notMem e]
  exact Set.ncard_le_ncard u

theorem point_count (V : Type) [AddCommGroup V] [Module F V] [Finite V] :
    (geom V).E.ncard + 1 = 2^finrank F V := by
  have e : (0:V) ∉ (geom V).E := fun a => a rfl
  have t : insert 0 (geom V).E = univ := by ext x; simp [ground,points,em]
  rw [← Set.ncard_insert_of_notMem e,t,Set.ncard_univ,binary_card]
