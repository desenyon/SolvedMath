import JointSets

/-! Retain one target u and all vertices of L that send only to u
or nowhere in U. Apply minimum order on the resulting induced graph. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y u : V}
  {p q : V → ℤ} {a : ℤ} {D : Finset V}

theorem Single.keep_edges (h : Single r x y) (k : Packed r)
    (cover : ∀ v, r y v → v = u ∨ v ∈ D)
    {i : V} (hi : i ∈ incoming r x \ crossInto r x D) (v : V) (iv : r i v) :
    v ∈ incoming r x \ crossInto r x D ∨ v = u ∨ v ∈ insert x (crossInto r x D) := by
  obtain ⟨ix,no⟩ := mem_sdiff.mp hi
  by_cases e : v = x
  · exact .inr (.inr (mem_insert.mpr (.inl e)))
  have ne : v ≠ y := by
    rintro rfl
    exact different k.oriented (mem_incoming.mp ix) ((h.flip k i).mp iv)
  rcases h.split k v e ne with vx|yv
  · by_cases z : v ∈ crossInto r x D
    · exact .inr (.inr (mem_insert.mpr (.inr z)))
    exact .inl (mem_sdiff.mpr ⟨mem_incoming.mpr vx,z⟩)
  exact .inr (.inl ((cover v yv).resolve_right fun z => no (mem_filter.mpr ⟨ix,v,z,iv⟩)))

theorem Single.bypass (h : Single r x y) (k : Packed r) (l : Levels r p q a)
    (cover : ∀ v, r y v → v = u ∨ v ∈ D) :
    excessL r p a x ≤ 3*p u + 2*weight p (crossInto r x D) := by
  let Y := crossInto r x D
  let S := incoming r x \ Y
  have sub : Y ⊆ incoming r x := filter_subset _ _
  have eq : weight p S + weight p Y = weight p (incoming r x) := weight_diff p sub
  have nx : x ∉ Y := fun hx => k.oriented.loopless x (mem_incoming.mp (sub hx))
  have pu := l.left u
  by_cases ne : S.Nonempty
  · have proper : S ≠ univ := fun e => k.oriented.loopless x
      (mem_incoming.mp (mem_sdiff.mp (e.symm ▸ mem_univ x : x ∈ S)).1)
    have edge (i) (hi : i ∈ S) (v) (iv : r i v) : v ∈ S ∨ v ∈ insert u (insert x Y) :=
      (h.keep_edges k cover hi v iv).imp_right mem_insert.mpr
    obtain ⟨i,_,bound⟩ := k.boundary ne proper (fun j => (l.left j).le) edge
    rw [l.out] at bound
    have cost := weight_union (fun j => (l.left j).le) {u} (insert x Y)
    rw [singleton_union] at cost
    unfold weight at cost
    rw [sum_singleton,sum_insert nx] at cost
    change excessL r p a x ≤ 3*p u + 2*weight p Y
    unfold weight excessL at *
    unfold weight
    omega
  have z : weight p S = 0 := by simp [weight,not_nonempty_iff_eq_empty.mp ne]
  obtain ⟨_,_,f,g⟩ := h.arithmetic k l
  have : 0 < weight p (incoming r x) :=
    lt_of_le_of_lt (sum_nonneg fun i _ => (l.left i).le) g
  change excessL r p a x ≤ 3*p u + 2*weight p Y
  omega

theorem Single.prune (h : Single r x y) (k : Packed r) (l : Levels r p q a)
    (yu : r y u) (cover : ∀ v, r y v → v = u ∨ v ∈ D) :
    excessL r p a x ≤ p u + 2*weight p (crossInto r x D) ∨
    2*weight p (incoming r x) ≤ 3*weight p (absent r x u) + 2*weight p (crossInto r x D) := by
  let Y := crossInto r x D
  let S := insert u (incoming r x \ Y)
  have hp (i) := (l.left i).le
  have sub : Y ⊆ incoming r x := filter_subset _ _
  have nx : x ∉ Y := fun hx => k.oriented.loopless x (mem_incoming.mp (sub hx))
  obtain ⟨ux,_,nux⟩ := mem_neutral.mp ((h.targets k u).mp yu)
  have nu : u ∉ incoming r x \ Y := fun hu => nux (mem_incoming.mp (mem_sdiff.mp hu).1)
  have eq : weight p S + weight p Y = p u + weight p (incoming r x) := by
    unfold S weight
    rw [sum_insert nu,add_assoc,sum_sdiff sub]
  have proper : S ≠ univ := by
    intro e
    rcases mem_insert.mp (e.symm ▸ mem_univ x : x ∈ S) with z|z
    · exact ux z.symm
    exact k.oriented.loopless x (mem_incoming.mp (mem_sdiff.mp z).1)
  obtain ⟨i,hi,b⟩ := k.weak_proper (insert_nonempty u (incoming r x \ Y)) proper hp
  change i ∈ S at hi
  change (∑ j ∈ S, coeff r i j * p j) ≤ 0 at b
  simp only [coeff,mark,sub_mul,add_mul,mul_assoc,ite_mul,one_mul,zero_mul,
    sum_sub_distrib,sum_add_distrib,sum_ite_eq,hi,ite_true,← mul_sum,← sum_filter] at b
  change 3*weight p (S.filter (r i)) + p i - weight p S ≤ 0 at b
  rcases mem_insert.mp hi with e|e
  · subst i
    right
    have into : incoming r x ⊆ (S.filter (r u)) ∪ (absent r x u ∪ Y) := by
      intro j hj
      by_cases uj : r u j
      · by_cases m : j ∈ Y
        · exact mem_union.mpr (.inr (mem_union.mpr (.inr m)))
        exact mem_union.mpr (.inl (mem_filter.mpr
          ⟨mem_insert.mpr (.inr (mem_sdiff.mpr ⟨hj,m⟩)),uj⟩))
      exact mem_union.mpr (.inr (mem_union.mpr (.inl (mem_absent.mpr ⟨mem_incoming.mp hj,uj⟩))))
    have le := (weight_mono hp into).trans (weight_union hp _ _)
    have := weight_union hp (absent r x u) Y
    change _ ≤ _ + 2*weight p Y
    omega
  left
  have into : firstNeighbors r i ⊆ S.filter (r i) ∪ insert x Y := by
    intro j hj
    have ij := mem_firstNeighbors.mp hj
    rcases h.keep_edges k cover e j ij with gi|gi|gi
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_insert.mpr (.inr gi),ij⟩))
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_insert.mpr (.inl gi),ij⟩))
    exact mem_union.mpr (.inr gi)
  have le := (weight_mono hp into).trans (weight_union hp _ _)
  have c : weight p (insert x Y) = p x + weight p Y := sum_insert nx
  have d := l.out i
  rw [formula] at d
  change 3*weight p (firstNeighbors r i) + p i - (∑ j, p j) = a at d
  change excessL r p a x ≤ p u + 2*weight p Y
  unfold excessL
  omega

end
end Triangle.Strict
