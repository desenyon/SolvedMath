module
public import N.Poly

@[expose] public section
noncomputable section
namespace Binary
open Module Submodule Finset
open scoped Classical

variable {d t : ℕ} {o : Space d → ℕ} {x : Space d}

theorem witness (a : x ∈ front (geom (Space d)) o t) :
    ∃ p : poly d t, p.val x = 1 ∧ ∀ y ∈ (geom (Space d)).E, o y < o x → p.val y = 0 := by
  obtain ⟨B,h,hx,g⟩ := a
  let b := coords h.1
  let s : Finset B := univ.filter fun i => o i.val < o x
  have q : s.card ≤ t := by
    have e : Subtype.val '' (s : Set B) ⊆ {y ∈ B | o y < o x} := by
      rintro _ ⟨i,hi,rfl⟩
      exact ⟨i.property,(mem_filter.mp hi).2⟩
    have w := (Set.ncard_le_ncard e).trans g
    rwa [Set.ncard_image_of_injective _ Subtype.val_injective,Set.ncard_coe_finset] at w
  refine ⟨⟨_,flat_poly s b.coord q⟩,?_,?_⟩
  · apply prod_eq_one
    intro i hi
    have r : (⟨x,hx⟩ : B) ≠ i := fun v =>
      (ne_of_lt (mem_filter.mp hi).2) (congrArg (fun z : B => o z.val) v.symm)
    have e : b.repr x = Finsupp.single (⟨x,hx⟩ : B) 1 := coord_self h.1 ⟨x,hx⟩
    rw [Basis.coord_apply,e,Finsupp.single_eq_of_ne r.symm,sub_zero]
  intro y hy z
  obtain ⟨i,a,p⟩ := coord_hit h hy z
  exact prod_eq_zero (mem_filter.mpr ⟨mem_univ i,a⟩) (sub_eq_zero.mpr p.symm)

theorem triangular {A : Set (Space d)} (ord : Set.InjOn o A)
    (p : A → poly d t) (a : ∀ i, (p i).val i.val = 1)
    (b : ∀ i j : A, o j.val < o i.val → (p i).val j.val = 0) :
    LinearIndependent F p := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  by_contra h
  let s := {j | g j ≠ 0}
  obtain ⟨j,u,v⟩ := Set.exists_min_image s (fun x : A => o x.val) (Set.toFinite _) ⟨i,h⟩
  have r := congrArg (fun z : poly d t => z.val j.val) hg
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Submodule.coe_zero,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at r
  rw [sum_eq_single_of_mem j (mem_univ j),a,mul_one] at r
  · exact u r
  intro k _ hk
  by_cases t : g k = 0
  · rw [t,zero_mul]
  have z : o j.val < o k.val := lt_of_le_of_ne (v k t) fun w =>
    hk (Subtype.ext (ord k.property j.property w.symm))
  rw [b _ _ z,mul_zero]

theorem front_size (ord : Set.InjOn o (geom (Space d)).E) :
    (front (geom (Space d)) o t).ncard ≤ (smallSets d t).card := by
  let A := front (geom (Space d)) o t
  choose p u v using fun i : A => witness i.property
  have t' := triangular (ord.mono front_sub) p u fun i j => v i _ (front_sub j.property)
  have w := t'.fintype_card_le_finrank.trans (poly_dim _ _)
  rwa [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at w
