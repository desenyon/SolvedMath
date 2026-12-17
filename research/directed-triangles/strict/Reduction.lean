import Forks

/-! A reduction of the unrestricted directed triangle problem. The test
class is defined without assuming triangle-freeness. It is enough to
exclude the displayed configurations. Their exclusion is not proved. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] [Nonempty V] {r : V → V → Prop}

structure Separated (r : V → V → Prop) (p q : V → ℤ) (a : ℤ) : Prop extends Levels r p q a where
  gap : a < dist p q
  forward : (∀ v, dist p q - a < p v) →
    ∀ j, rise p q j ≤ (((Triangle.incoming r j).card : ℤ)+1)*(dist p q-a)
  backward : (∀ v, dist p q - a < q v) →
    ∀ j, rise q p j ≤ (((firstNeighbors r j).card : ℤ)+1)*(dist p q-a)

structure Candidate (r : V → V → Prop) : Prop where
  oriented : IsOriented r
  connected : Irreducible r
  prime : PrimeSet r univ
  four : Squares r univ
  paths : ∀ x y, y ∈ neutral r x → ∃ v, r x v ∧ r v y
  outFork : ¬ OutTournaments r univ
  inFork : ¬∀ x ∈ (univ : Finset V), CompleteOn r (leftRows r univ x)
  orderTest : Reflects r
  reverseTest : Reflects (rev r)
  responses : ∀ i, ∃ w, Response r i w
  reverseResponses : ∀ i, ∃ w, Response (rev r) i w
  systems : ∃ p q a, Separated r p q a

def Reduced : Prop := ∀ (W : Type) [Fintype W] [Nonempty W] (s : W → W → Prop),
  Candidate s → HasTriangle s

theorem Packed.candidate (k : Packed r) : Candidate r := by
  have hr := k.oriented
  have ht := k.free
  have f := k.reflects
  obtain ⟨p,q,a,h⟩ := f.levels
  refine ⟨hr,paths_connected k.paths,k.prime,k.paths.sq,
    fun _ _ ne => k.via ne,k.forks.1,k.forks.2,f,f.reverse,f.response,f.reverse.response,
    p,q,a,h,h.separated hr ht f,fun hp j => h.local_bound hr ht f j hp,?_⟩
  intro hp j
  have e := h.reverse.local_bound (reverse_oriented hr) (reverse_free ht) f.reverse j
  rw [h.symmetric] at e
  exact e hp

theorem triangle_iff_reduced : TriangleCase ↔ Reduced := by
  rw [triangle_iff_weighted]
  constructor
  · exact fun h W _ _ s k => h W s k.oriented k.orderTest.feasible
  intro h
  by_contra hn
  obtain ⟨W,fw,nw,s,k⟩ := choose_packed hn
  exact k.free (h W s k.candidate)

end
end Triangle.Strict
