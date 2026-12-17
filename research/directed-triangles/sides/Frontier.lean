import Nine

/-! Combine the two-sided restrictions, the new order bound and
the sharper gap. No proof of the unrestricted case is assumed. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] [Nonempty V] {r : V → V → Prop} {p q : V → ℤ} {a : ℤ}

theorem Levels.sharper (l : Levels r p q a) (k : Packed r) :
    ((Fintype.card V : ℤ)-4)*a ≤ ((Fintype.card V : ℤ)-5)*dist p q := by
  classical
  have n := k.nine
  by_cases ex : ∃ x y, Single r x y
  · obtain ⟨x,y,h⟩ := ex
    have g := (h.rise k l).2.2
    have pos := l.pos
    have b := mul_le_mul_of_nonneg_right
      (show (2:ℤ) ≤ (Fintype.card V : ℤ)-5 by omega)
      (show 0 ≤ dist p q - a by omega)
    rw [mul_sub ((Fintype.card V : ℤ)-5),sub_mul,sub_mul] at b
    rw [sub_mul,sub_mul]
    omega
  have cap : PriceCap r p q ((Fintype.card V : ℤ)-4) := by
    refine ⟨by omega,?_⟩
    intro j v _ _ _
    have deg : 2 ≤ (firstNeighbors r j).card := by
      have := k.good.out j
      by_contra! bad
      obtain ⟨u,e⟩ := card_eq_one.mp (by omega : (firstNeighbors r j).card = 1)
      exact ex ⟨j,u,fun i => (show i ∈ firstNeighbors r j ↔ r j i from mem_firstNeighbors).symm.trans
        (by rw [e,mem_singleton])⟩
    have := k.two_neutrals j
    have part := Triangle.partition k.oriented j
    have := discount_le r j v
    omega
  have t := l.cap_gap k.toLeast cap
  rwa [show (Fintype.card V : ℤ)-4-1 = (Fintype.card V : ℤ)-5 by omega] at t

structure Limits (r : V → V → Prop) : Prop extends Restrictions r where
  sharper : ∀ (p q : V → ℤ) (a : ℤ), Levels r p q a →
    ((Fintype.card V : ℤ)-4)*a ≤ ((Fintype.card V : ℤ)-5)*dist p q
  branch : Fintype.card V ≤ 9 → Branches r
  sides : ∀ {x y}, Single r x y → 4 ≤ (incoming r x).card ∧ 4 ≤ (firstNeighbors r y).card
  escape : ∀ {x y}, Single r x y → Escape r x y
  many : ∀ {x y u}, Single r x y → (sinks r y).Nonempty → Outside r x y (sinks r y) u →
    ∃ w, Outside r x y (sinks r y) w ∧ w ≠ u
  cost : ∀ {x y S}, Single r x y → S ⊆ firstNeighbors r y → Guards r x y S →
    ∀ (p q : V → ℤ) (a : ℤ), Levels r p q a →
      excessL r p a x + 8*a + 2*weight p (firstNeighbors r y) ≤
        2*weight p S + 6*∑ v ∈ S, weight p (localOut r y v)

theorem Packed.limits (k : Packed r) : Limits r :=
  ⟨k.restrictions,fun _ _ _ l => l.sharper k,k.branches,fun h => ⟨h.four_in k,h.four_out k⟩,
   fun h => h.escape k,fun h => h.no_unique k,fun h sub g _ _ _ l => h.outflow k l sub g⟩

def LimitedCase : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (r : V → V → Prop),
    9 ≤ Fintype.card V → FinalClass r → Limits r → Limits (rev r) → HasTriangle r

theorem triangle_iff_limited : TriangleCase ↔ LimitedCase := by
  rw [triangle_iff_weighted]
  constructor
  · exact fun h W _ _ s _ k _ _ => h W s k.oriented k.orderTest.feasible
  intro h
  by_contra hn
  obtain ⟨W,fw,nw,s,k⟩ := choose_packed hn
  exact k.free (h W s k.nine k.finalClass k.limits k.reverse.limits)

end
end Triangle.Strict
