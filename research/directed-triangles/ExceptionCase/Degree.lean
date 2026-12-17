import ExceptionCase.Pair

/-! Consequences in terms of the two smallest indegrees. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {d : ℕ}

theorem at_least_four [Nonempty V] (hr : IsOriented r) (ht : ¬HasTriangle r)
    (ho : ∀ x, 0 < (firstNeighbors r x).card) : 4 ≤ Fintype.card V := by
  classical
  let a := Classical.arbitrary V
  obtain ⟨b,hb⟩ := card_pos.mp (ho a)
  obtain ⟨c,hc⟩ := card_pos.mp (ho b)
  obtain ⟨e,he⟩ := card_pos.mp (ho c)
  have ab := mem_firstNeighbors.mp hb
  have bc := mem_firstNeighbors.mp hc
  have ce := mem_firstNeighbors.mp he
  have hae : a ≠ e := by rintro rfl; exact ht ⟨a,b,c,ab,bc,ce⟩
  simpa [different hr ab,different hr bc,different hr ce,apart hr ab bc,apart hr bc ce,hae]
    using card_le_univ ({a,b,c,e} : Finset V)

theorem d_ge_two [Nonempty V] (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hn : Fintype.card V ≤ 3*d) (ho : ∀ u, d ≤ (firstNeighbors r u).card) : 2 ≤ d := by
  have := Fintype.card_pos (α := V)
  have := at_least_four hr ht (fun u => lt_of_lt_of_le (by omega : 0 < d) (ho u))
  omega

theorem second_bound [DecidableEq V] (hr : IsOriented r) (ht : ¬HasTriangle r) (x : V) :
    (secondNeighbors r x).card ≤ (neutral r x).card := by
  apply card_le_card
  intro u hu
  obtain ⟨_,hn,t,h₁,h₂⟩ := mem_secondNeighbors.mp hu
  exact mem_neutral.mpr ⟨(apart hr h₁ h₂).symm,hn,fun h => ht ⟨x,t,u,h₁,h₂,h⟩⟩

/-- In any triangle-free oriented graph of positive minimum outdegree d,
some two distinct vertices pass the following test involving only indegrees. -/
theorem degree_product [Nonempty V] (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hp : 0 < d) (ho : ∀ u, d ≤ (firstNeighbors r u).card) :
    ∃ x y, y ≠ x ∧ 2*d + (incoming r x).card + 1 ≤ Fintype.card V ∧
      d*d ≤ (Fintype.card V - (d + (incoming r x).card + 1)) *
        (Fintype.card V - (d + (incoming r y).card + 1)) := by
  classical
  obtain ⟨x,y,hne,hx,hxy⟩ := two_step_product hr (fun u => hp.trans_le (ho u))
  have h (v : V) : (secondNeighbors r v).card ≤
      Fintype.card V - (d + (incoming r v).card + 1) := by
    have := partition hr v
    have := ho v
    have := second_bound hr ht v
    omega
  have := h x
  have := ho x
  refine ⟨x,y,hne,by omega,?_⟩
  exact (Nat.mul_le_mul (ho x) (ho y)).trans (hxy.trans (Nat.mul_le_mul (h x) (h y)))

private theorem strict_product {a b d : ℕ} (ha : a ≤ d+1) (hb : b+1 ≤ d) :
    a*b < d*d := by
  have h₁ := Nat.mul_le_mul_right b ha
  have h₂ := Nat.mul_le_mul_left d hb
  rw [Nat.add_mul,Nat.one_mul] at h₁
  rw [Nat.mul_add,Nat.mul_one] at h₂
  omega

/-- A single exceptional vertex must have a deficit of at least three. -/
theorem deficit [Nonempty V] (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hn : Fintype.card V ≤ 3*d) (ho : ∀ u, d ≤ (firstNeighbors r u).card)
    {a : V} (hi : ∀ u, u ≠ a → d ≤ (incoming r u).card) :
    (incoming r a).card + 3 ≤ d := by
  have hp := d_ge_two hr ht hn ho
  obtain ⟨x,y,hne,hx,hxy⟩ := degree_product hr ht (show 0 < d by omega) ho
  have he : x = a := by by_contra h; have := hi x h; omega
  subst x
  have := hi y hne
  by_contra hf
  exact (not_lt_of_ge hxy) (strict_product (by omega) (by omega))

theorem triangle_of_one_deficit_two [Nonempty V] (hr : IsOriented r)
    (hn : Fintype.card V ≤ 3*d) (ho : ∀ u, d ≤ (firstNeighbors r u).card)
    {a : V} (hi : ∀ u, u ≠ a → d ≤ (incoming r u).card)
    (ha : d ≤ (incoming r a).card + 2) : HasTriangle r := by
  by_contra ht
  have := deficit hr ht hn ho hi
  omega

end
end Triangle
