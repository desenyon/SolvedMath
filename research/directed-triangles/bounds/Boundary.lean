import FinalForm

/-! Local expansion constraints at minimum weighted order. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] {r : V → V → Prop} {p : V → ℤ}
  {S B : Finset V}

theorem Least.weak_proper (k : Least r) (hs : S.Nonempty) (hne : S ≠ univ)
    (hp : ∀ x, 0 ≤ p x) :
    ∃ x ∈ S, (∑ y ∈ S, coeff r x y * p y) ≤ 0 := by
  classical
  let T := S.filter fun i => 0 < p i
  have sub : T ⊆ S := filter_subset _ _
  have eq (x : V) : ∑ y ∈ T, coeff r x y * p y = ∑ y ∈ S, coeff r x y * p y := by
    refine sum_subset sub ?_
    intro y hy h
    have f : p y = 0 := le_antisymm (not_lt.mp fun e => h (mem_filter.mpr ⟨hy,e⟩)) (hp y)
    rw [f,mul_zero]
  by_cases h : T.Nonempty
  · have ne : T ≠ univ := fun he => hne (univ_subset_iff.mp (he ▸ sub))
    obtain ⟨x,hx,hb⟩ := k.proper h ne (w := p) (fun _ hy => (mem_filter.mp hy).2)
    exact ⟨x,sub hx,by rwa [← eq]⟩
  obtain ⟨x,hx⟩ := hs
  exact ⟨x,hx,by rw [← eq,not_nonempty_iff_eq_empty.mp h,sum_empty]⟩

theorem Least.boundary (k : Least r) (hs : S.Nonempty) (hne : S ≠ univ)
    (hp : ∀ i, 0 ≤ p i) (hc : ∀ y ∈ S, ∀ v, r y v → v ∈ S ∨ v ∈ B) :
    ∃ y ∈ S, (∑ i, p i) + evalRow r p y ≤ (∑ i ∈ S, p i) + 3*(∑ i ∈ B, p i) := by
  classical
  obtain ⟨y,hy,h⟩ := k.weak_proper hs hne hp
  refine ⟨y,hy,?_⟩
  simp only [coeff,mark,sub_mul,add_mul,mul_assoc,ite_mul,one_mul,zero_mul,
    sum_sub_distrib,sum_add_distrib,sum_ite_eq,hy,ite_true,← mul_sum,← sum_filter] at h
  change 3*(∑ i ∈ S.filter (r y), p i) + p y - (∑ i ∈ S, p i) ≤ 0 at h
  have sub : firstNeighbors r y ⊆ (S.filter (r y)) ∪ B := by
    intro v hv
    have e := mem_firstNeighbors.mp hv
    exact mem_union.mpr ((hc _ hy _ e).imp_left fun hv' => mem_filter.mpr ⟨hv',e⟩)
  have l := sum_le_sum_of_subset_of_nonneg sub (f := p) (fun i _ _ => hp i)
  have m : (∑ i ∈ (S.filter (r y)) ∪ B, p i) + (∑ i ∈ (S.filter (r y)) ∩ B, p i) =
      (∑ i ∈ S.filter (r y), p i) + (∑ i ∈ B, p i) := sum_union_inter
  have n : 0 ≤ ∑ i ∈ (S.filter (r y)) ∩ B, p i := sum_nonneg fun i _ => hp i
  rw [formula]
  omega

theorem Least.local_expansion (k : Least r) (hp : ∀ i, 0 ≤ p i) (x : V) :
    ∃ y, r x y ∧ (∑ i, p i) + evalRow r p y ≤
      massOut r p x + 3*(∑ i ∈ neutral r x, p i) := by
  have ne : firstNeighbors r x ≠ univ := by
    intro e
    exact k.oriented.loopless x (mem_firstNeighbors.mp (e.symm ▸ mem_univ x))
  obtain ⟨y,hy,h⟩ := k.boundary (card_pos.mp (k.good.out x)) ne hp
    (B := neutral r x) (fun _ hy _ e => (two_steps k.oriented k.free
      (mem_firstNeighbors.mp hy) e).imp_left mem_firstNeighbors.mpr)
  exact ⟨y,mem_firstNeighbors.mp hy,h⟩

end
end Triangle.Strict
