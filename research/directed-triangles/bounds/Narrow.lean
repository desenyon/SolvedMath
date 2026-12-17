import PairWeights

/-! Further necessary conditions, in both directions. The reduced
triangle statement still needs a proof. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] [Nonempty V] {r : V → V → Prop}

structure Restrictions (r : V → V → Prop) : Prop where
  nonneighbors : ∀ x, 2 ≤ (neutral r x).card
  singles : ∀ {x y u v}, Single r x y → Single r u v → x = u
  paired : ∀ {x y}, Single r x y → Single (rev r) y x ∧ Residual r x y
  moment : ∀ (w : V → ℤ) (b : ℤ), (∀ i, 0 ≤ w i) → (∀ i, b ≤ evalRow r w i) →
    4*(∑ v, (w v)^2) + 5*(∑ v, w v * evalRow r w v) + 3*(∑ i, w i)*b ≤ (∑ v, w v)^2
  localMass : ∀ (p q : V → ℤ) (a : ℤ), Levels r p q a → ∀ x,
    2*((∑ v, p v)+a) + p x ≤ 9*∑ v ∈ neutral r x, p v
  concentration : ∀ (p q : V → ℤ) (a : ℤ), Levels r p q a →
    4*(∑ v, (p v)^2) + 8*a*(∑ i, p i) ≤ (∑ v, p v)^2
  gap : ∀ (p q : V → ℤ) (a : ℤ), Levels r p q a →
    ((Fintype.card V : ℤ)-3)*a ≤ ((Fintype.card V : ℤ)-4)*dist p q
  adaptive : ∀ (p q : V → ℤ) (a K : ℤ), Levels r p q a → PriceCap r p q K →
    K*a ≤ (K-1)*dist p q
  joint : ∀ (p q b : V → ℤ) (a m : ℤ), Levels r p q a → Admissible r p q b m →
    (∀ i, massOut r b i ≤ m*p i) → (∑ j, b j) ≤ m*(dist p q-a)
  pairGap : ∀ (p q : V → ℤ) (a : ℤ), Levels r p q a → ∀ {x y}, Single r x y →
    9*a ≤ 5*(q x-p x) ∧ 9*a ≤ 5*(p y-q y) ∧ 9*a ≤ 5*dist p q

theorem Packed.restrictions (k : Packed r) : Restrictions r :=
  ⟨k.two_neutrals,fun h m => k.unique_single h m,fun h => ⟨h.flip k,h.residual k⟩,
    fun _ _ => k.moment,fun _ _ _ l => l.neutral_mass k.toLeast,fun _ _ _ l => l.concentration k.toLeast,
    fun _ _ _ l => l.order_gap k.toLeast k.finalClass.size,fun _ _ _ _ l => l.cap_gap k.toLeast,
    fun _ _ _ _ _ l => l.joint k.oriented k.free k.reflects,
    fun _ _ _ l _ _ h => h.rise k l⟩

def NarrowCase : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (r : V → V → Prop),
    FinalClass r → Restrictions r → Restrictions (rev r) → HasTriangle r

theorem triangle_iff_narrow : TriangleCase ↔ NarrowCase := by
  rw [triangle_iff_weighted]
  constructor
  · exact fun h W _ _ s k _ _ => h W s k.oriented k.orderTest.feasible
  intro h
  by_contra hn
  obtain ⟨W,fw,nw,s,k⟩ := choose_packed hn
  exact k.free (h W s k.finalClass k.restrictions k.reverse.restrictions)

end
end Triangle.Strict
