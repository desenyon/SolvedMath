import Independent.Obstruction

/-! A triangle criterion expressed through the numbers of successors and
non-neighbors, and its specialization at the one-third threshold. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {K : Finset V} {z p : V} {d : ℕ}

theorem split_support [Nonempty V] (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hz : Receives r K z)
    (hin : ∀ u ∈ K, (neutral r u).card ≤ (firstNeighbors r u).card + 1)
    (hout : ∀ u ∉ K, (neutral r u).card < (firstNeighbors r u).card ∨
      ((neutral r u).card ≤ (firstNeighbors r u).card ∧ r u z)) :
    ∃ T, Balanced r T ∧ SplitAt r T K z := by
  let b := (fun _ : V => (1 : ℤ)) + atom z 1
  have hp (v : V) : 0 < b v := by
    simp [b,atom]
    split <;> decide
  have hs (v : V) : score r v b =
      ((firstNeighbors r v).card : ℤ) - (neutral r v).card + entry r v z := by
    unfold b
    rw [score_add,score_atom]
    simp [score]
  have hm (u : V) : 0 ≤ score r u b := by
    rw [hs]
    by_cases hu : u ∈ K
    · rw [entry_one.mpr (hz u hu)]
      have := hin u hu
      omega
    rcases hout u hu with h|⟨h,huz⟩
    · have := entry_limits r u z
      omega
    rw [entry_one.mpr huz]
    omega
  obtain ⟨T,hT,he⟩ := balanced_exists hr ht b hp hm
  refine ⟨T,hT,?_⟩
  intro u hu hne
  have heq := he u hu
  rw [hs] at heq
  rcases hout u hne with h|⟨h,huz⟩
  · have := entry_limits r u z
    omega
  rw [entry_one.mpr huz] at heq
  omega

/-- The size of the independent set is unrestricted. No regularity or
one-third hypothesis is needed for the local comparison. -/
theorem independent_triangle (hr : IsOriented r) (hc : Irreducible r)
    (ho : ∀ u, 0 < (firstNeighbors r u).card)
    (hne : K.Nonempty) (hk : IndependentSet r K) (hp : Feeds r K p) (hz : Receives r K z)
    (hin : ∀ u ∈ K, (neutral r u).card ≤ (firstNeighbors r u).card + 1)
    (hout : ∀ u ∉ K, (neutral r u).card < (firstNeighbors r u).card ∨
      ((neutral r u).card ≤ (firstNeighbors r u).card ∧ r u z)) :
    HasTriangle r := by
  by_contra ht
  let : Nonempty V := ⟨p⟩
  let s := ExtendAt r K z
  obtain ⟨hs,hts,hfill⟩ := extend_graph hr ht hne hz
  have hzs : Receives s K z := fun x hx => .inl (hz x hx)
  have hks : IndependentSet s K := by
    intro x hx y hy he
    exact he.elim (hk x hx y hy) fun h => hz.outside hr (h.1 ▸ hy)
  have hneut (u : V) : (neutral s u).card ≤ (neutral r u).card := by
    apply card_le_card
    intro v hv
    obtain ⟨hne',h₁,h₂⟩ := mem_neutral.mp hv
    exact mem_neutral.mpr ⟨hne',fun h => h₁ (.inl h),fun h => h₂ (.inl h)⟩
  have hdeg := extend_out r K z
  obtain ⟨T,hT,hsplit⟩ := split_support hs hts hzs
    (fun u hu => (hneut u).trans ((hin u hu).trans (Nat.add_le_add_right (hdeg u) 1)))
    (fun u hu => (hout u hu).imp
      (fun hl => lt_of_le_of_lt (hneut u) (lt_of_lt_of_le hl (hdeg u)))
      (fun h => ⟨(hneut u).trans (h.1.trans (hdeg u)),.inl h.2⟩))
  obtain ⟨u,hu,hup⟩ := hT.cover hs hts (extend_connected hc K z)
    (fun u => lt_of_lt_of_le (ho u) (hdeg u)) p
  have hku : u ∉ K := fun h => hs.asymmetric hup (.inl (hp u h))
  obtain ⟨x,hx,hxu⟩ := hT.received hs hts hfill hzs hsplit hks hu hku
  exact hts ⟨p,x,u,.inl (hp x hx),hxu,hup⟩

theorem connected_two_below [Nonempty V] (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hn : Fintype.card V ≤ 3*d) (ho : ∀ u, d ≤ (firstNeighbors r u).card)
    (hi : ∀ u, d ≤ (incoming r u).card + 2) : Irreducible r := by
  classical
  have hd := d_ge_two hr ht hn ho
  intro S hne hcl
  have hsize := closed_extra (d := d+1) hr ht (by omega)
    (fun u => Nat.add_le_add_right (ho u) 1) hne hcl
  apply eq_univ_of_forall
  intro y
  by_contra hy
  have hdisj : Disjoint S (insert y (incoming r y)) := by
    apply disjoint_left.mpr
    intro u hu hyu
    rcases mem_insert.mp hyu with rfl|hyu
    · exact hy hu
    exact hy (hcl hu (mem_incoming.mp hyu))
  have hh := card_le_univ (S ∪ insert y (incoming r y))
  rw [card_union_of_disjoint hdisj,card_insert_of_notMem (by simp [hr.loopless y])] at hh
  have := hi y
  omega

theorem independent_threshold (hr : IsOriented r)
    (hn : Fintype.card V ≤ 3*d) (ho : ∀ u, d ≤ (firstNeighbors r u).card)
    (hi : ∀ u, d ≤ (incoming r u).card + 2) (hl : Low r d ⊆ K)
    (hne : K.Nonempty) (hk : IndependentSet r K) (hp : Feeds r K p) (hz : Receives r K z) :
    HasTriangle r := by
  let : Nonempty V := ⟨p⟩
  by_contra ht
  have hd := d_ge_two hr ht hn ho
  apply ht
  apply independent_triangle hr (connected_two_below hr ht hn ho hi)
    (fun u => lt_of_lt_of_le (by omega) (ho u)) hne hk hp hz
  · intro u _
    have := partition hr u
    have := ho u
    have := hi u
    omega
  intro u hu
  left
  have hh : d ≤ (incoming r u).card := le_of_not_gt fun h => hu (hl (mem_low.mpr h))
  have := partition hr u
  have := ho u
  omega

end
end Triangle
