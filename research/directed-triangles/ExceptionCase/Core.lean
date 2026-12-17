import ExceptionCase.Share

/-! An extra unit in the size of a closed set, and connectivity of the tight rows. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {d : ℕ}

/-- Equality at order 2k+1 would give a vertex with no predecessor in the set.
Deleting it would leave a smaller nonempty closed set. -/
theorem closed_extra (hr : IsOriented r) (ht : ¬HasTriangle r) (hp : 2 ≤ d)
    (ho : ∀ u, d ≤ (firstNeighbors r u).card + 1)
    {X : Finset V} (hx : X.Nonempty) (hc : ClosedOut r X) : 2*d ≤ X.card := by
  classical
  have hk : ∀ u, d-1 ≤ (firstNeighbors r u).card :=
    fun u => Nat.sub_le_iff_le_add.mpr (ho u)
  by_contra hsmall
  obtain ⟨a,ha⟩ := hx
  let w : V → ℕ := fun y => 0 + if y ∈ X then 1 else 0
  obtain ⟨u,hu,h⟩ := weighted hr ht w ⟨a,by simp [w,ha]⟩
  have hum : u ∈ X := by by_contra hn; simp [w,hn] at hu
  have hsub : firstNeighbors r u ⊆ X := fun _ hv => hc hum (mem_firstNeighbors.mp hv)
  unfold w at h
  rw [sum_bonus,sum_bonus,inter_eq_left.mpr hsub] at h
  simp only [sum_const_zero,zero_add,mul_one] at h
  let Z := neutral r u ∩ X
  have hd : Disjoint (firstNeighbors r u) Z :=
    disjoint_left.mpr fun _ h₁ h₂ =>
      (mem_neutral.mp (mem_inter.mp h₂).1).2.1 (mem_firstNeighbors.mp h₁)
  have hn : u ∉ firstNeighbors r u ∪ Z := by simp [Z,hr.loopless u]
  have he : insert u (firstNeighbors r u ∪ Z) = X := by
    apply eq_of_subset_of_card_le
    · exact insert_subset hum (union_subset hsub inter_subset_right)
    rw [card_insert_of_notMem hn,card_union_of_disjoint hd]
    have := ho u
    change (firstNeighbors r u).card ≤ Z.card at h
    omega
  have hc' : ClosedOut r (X.erase u) := by
    intro v y hv hvy
    obtain ⟨hvu,hv'⟩ := mem_erase.mp hv
    refine mem_erase.mpr ⟨?_,hc hv' hvy⟩
    rintro rfl
    rw [← he] at hv'
    rcases mem_union.mp ((mem_insert.mp hv').resolve_left hvu) with hv₁ | hv₂
    · exact hr.asymmetric hvy (mem_firstNeighbors.mp hv₁)
    exact (mem_neutral.mp (mem_inter.mp hv₂).1).2.2 hvy
  have hcard := card_erase_add_one hum
  have hbase := closed_size hr ht hk ⟨a,ha⟩ hc
  have h' := closed_size hr ht hk (card_pos.mp (by omega : 0 < (X.erase u).card)) hc'
  omega

theorem core_cover [Nonempty V] (hr : IsOriented r) (ht : ¬HasTriangle r) (hp : 2 ≤ d)
    (ho : ∀ u, d ≤ (firstNeighbors r u).card + 1)
    (hi : ∀ u, Fintype.card V ≤ (incoming r u).card + 2*d)
    (hb : ∀ u, (neutral r u).card ≤ (firstNeighbors r u).card) :
    ∀ y, ∃ v, Tight r v ∧ r v y := by
  classical
  obtain ⟨X,hX,hc,hcov⟩ := closed_cover hr ht hb
  obtain ⟨v,hv,_⟩ := hX (fun _ => 0)
  have h₁ := ho v
  have h₂ := card_le_card hv
  have hs := closed_extra hr ht hp ho (card_pos.mp (by omega : 0 < X.card)) hc
  intro y
  apply hcov
  by_contra hy
  have h : Disjoint X (insert y (incoming r y)) := by
    apply disjoint_left.mpr
    intro t htx hty
    rcases mem_insert.mp hty with rfl | hty
    · exact hy htx
    exact hy (hc htx (mem_incoming.mp hty))
  have hh := card_le_univ (X ∪ insert y (incoming r y))
  rw [card_union_of_disjoint h,card_insert_of_notMem (by simp [hr.loopless y])] at hh
  have := hi y
  omega

end
end Triangle
