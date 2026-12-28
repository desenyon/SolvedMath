module
public import N.Peel
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
noncomputable section
namespace Gap
open Module Set Submodule
open scoped Classical

variable {K : Type} [Field K] [Fintype K] {d : ℕ} {S T : Set (Vec K d)}

def pt (x : Vec K d) : K × Vec K d := (1,x)

theorem dim_span (h : LinearIndepOn K pt S) : finrank K (span K (pt '' S)) = S.ncard := by
  have a := finrank_span_eq_card h.linearIndependent
  have z : Set.range (fun x : S => pt x.val) = pt '' S := by ext x; simp
  rw [← z,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  exact a

theorem aug (h : LinearIndepOn K pt S) (g : LinearIndepOn K pt T) (l : S.ncard < T.ncard) :
    ∃ x ∈ T, x ∉ S ∧ LinearIndepOn K pt (insert x S) := by
  by_cases u : ∀ x ∈ T, pt x ∈ span K (pt '' S)
  · have e : span K (pt '' T) ≤ span K (pt '' S) := by
      apply span_le.mpr
      rintro _ ⟨x,a,rfl⟩
      exact u x a
    rw [← dim_span h,← dim_span g] at l
    exact (not_lt_of_ge (Submodule.finrank_mono e) l).elim
  push Not at u
  obtain ⟨x,hx,z⟩ := u
  have b : x ∉ S := fun a => z (subset_span (mem_image_of_mem _ a))
  exact ⟨x,hx,b,(linearIndepOn_insert b).mpr ⟨h,z⟩⟩

def plane (K : Type) [Field K] [Fintype K] (d : ℕ) : Matroid (Vec K d) :=
  (IndepMatroid.ofFinite (Set.toFinite univ) (LinearIndepOn K pt)
    (linearIndepOn_empty _ _) (fun _ _ h u => h.mono u) (fun _ _ => aug)
    (fun _ _ => subset_univ _)).matroid

theorem linear_iff : (plane K d).Indep S ↔ LinearIndepOn K pt S := by
  unfold plane
  exact IndepMatroid.matroid_indep_iff

theorem simple (x y : Vec K d) : (plane K d).Indep {x,y} := by
  apply linear_iff.mpr
  rw [linearIndepOn_insert_iff,image_singleton]
  constructor
  · apply (linearIndepOn_singleton_iff K).mpr
    simp [pt]
  intro h
  obtain ⟨a,j⟩ := Submodule.mem_span_singleton.mp h
  have b : a = 1 := by simpa [pt] using congrArg Prod.fst j
  subst a
  rw [one_smul] at j
  exact congrArg Prod.snd j.symm

theorem basis_span (h : (plane K d).IsBasis S T) :
    span K (pt '' T) = span K (pt '' S) := by
  refine le_antisymm (span_le.mpr ?_) (span_mono (image_mono h.subset))
  rintro _ ⟨x,hx,rfl⟩
  by_contra a
  have e : x ∉ S := fun b => a (subset_span (mem_image_of_mem _ b))
  exact e (h.mem_of_insert_indep hx (linear_iff.mpr
    ((linearIndepOn_insert e).mpr ⟨linear_iff.mp h.indep,a⟩)))

theorem rank_eq (S : Set (Vec K d)) :
    ((plane K d).eRk S).toNat = finrank K (span K (pt '' S)) := by
  obtain ⟨I,h⟩ := (plane K d).exists_isBasis S (subset_univ _)
  rw [h.eRk_eq_encard,basis_span h,dim_span (linear_iff.mp h.indep)]
  rfl

theorem rank_whole (K : Type) [Field K] [Fintype K] (d : ℕ) :
    (plane K d).eRank.toNat = d+1 := by
  have s : span K (pt '' (plane K d).E) = ⊤ := by
    apply top_unique
    rintro ⟨a,x⟩ _
    have b (y : Vec K d) : pt y ∈ span K (pt '' (plane K d).E) :=
      subset_span (mem_image_of_mem _ (mem_univ y))
    have t := add_mem (smul_mem _ (a-1) (b 0)) (b x)
    simpa [pt,Prod.smul_mk,Prod.mk_add_mk] using t
  rw [← Matroid.eRk_ground,rank_eq,s,finrank_top,finrank_prod]
  simp [Vec,add_comm]

theorem population (K : Type) [Field K] [Fintype K] (d : ℕ) :
    (plane K d).E.ncard = (Fintype.card K)^d := by
  change (univ : Set (Vec K d)).ncard = _
  rw [ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin]

theorem small_flat (S : Set (Vec K d)) (h : ((plane K d).eRk S).toNat ≤ d) :
    (Fintype.card K - 1) * S.ncard ≤ (Fintype.card K)^d := by
  let P := span K (pt '' S)
  let f : Kˣ × S → P := fun z =>
    ⟨(z.1:K) • pt z.2.val,smul_mem _ _ (subset_span (mem_image_of_mem _ z.2.property))⟩
  have g : Function.Injective f := by
    rintro ⟨a,x⟩ ⟨b,y⟩ w
    have l := congrArg Subtype.val w
    have u : a = b := Units.ext (by simpa [pt,f] using congrArg Prod.fst l)
    subst b
    have c : pt x.val = pt y.val := (smul_right_injective _ a.ne_zero) l
    exact Prod.ext rfl (Subtype.ext (congrArg Prod.snd c))
  rw [rank_eq] at h
  have t := Fintype.card_le_of_injective _ g
  rw [Fintype.card_prod,Fintype.card_units,← @Nat.card_eq_fintype_card S _,
    Nat.card_coe_set_eq,Module.card_eq_pow_finrank (K:=K) (V:=P)] at t
  exact t.trans (Nat.pow_le_pow_right Fintype.card_pos h)
