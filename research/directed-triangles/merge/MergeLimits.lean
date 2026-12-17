import ProductBound
import PairScore
import CrossLimits

/-! Necessary conditions that do not use any solver traces. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop}

structure MergeLimits (r : V → V → Prop) : Prop extends CrossLimits r where
  common : ∀ {p q : V → ℤ} {a} {B M : Finset V}, Levels r p q a →
    2 ≤ B.card → (∀ i ∈ B, ∀ j ∈ M, r i j) → weight p B + 3*weight p M ≤ ∑ i, p i
  pairs : ∀ {p q : V → ℤ} {a} {x y : V}, Levels r p q a → x ≠ y →
    (∑ i, p i) + 2*a ≤ 3*weight p (firstNeighbors r x ∪ firstNeighbors r y)
  spread : ∀ {p q : V → ℤ} {a} {x y z : V}, Levels r p q a → r x y → r x z → y ≠ z →
    4*a + max (p x) (q x) + |p x - q x| ≤ 3*dist p q + 3*weight p (localUnion r x y z)
  sinkCount : ∀ {p q : V → ℤ} {a}, Levels r p q a → 2*dist p q < 3*a →
    ∀ x, (sinks r x).card ≤ 1
  merge : ∀ {p q : V → ℤ} {a c x y} {S D : Finset V}, Single r x y → Levels r p q a →
    S ⊆ incoming r x → (∀ i ∈ S, portion r (firstNeighbors r y) i ⊆ D) →
    (∀ i ∈ S, weight p (portion r (firstNeighbors r y) i) ≤ c) →
    excessL r p a x ≤ c + 2*weight p (incoming r x \ S) ∨
      3*weight p (commonReceivers r S D) ≤ weight p S
  cap : ∀ {p q : V → ℤ} {a x y}, Single r x y → Levels r p q a →
    let b := excessL r p a x
    b*(b+1) ≤ 4*cappedSum r p x y b 3
  strongCap : ∀ {p q : V → ℤ} {a x y}, Single r x y → Levels r p q a →
    weight p (incoming r x) < 3*weight p (allReceive r x y) →
    let b := excessL r p a x
    b*(b+1) ≤ 4*cappedSum r p x y b 1

theorem Packed.merge_limits [Nonempty V] (k : Packed r) : MergeLimits r :=
  ⟨k.cross_limits,fun l n e => k.biclique l n e,fun l n => k.pair_union l n,
    fun l h e n => k.pair_spread l h e n,fun l d x => (k.few_sinks l d x).1,
    fun h l s d c => h.compress k l s d c,fun h l => h.capped k l,
    fun h l m => h.capped_strong k l m⟩

end
end Triangle.Strict
