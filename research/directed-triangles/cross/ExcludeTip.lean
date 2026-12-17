import Incidence

/-! Add the local inequalities over all of L. The final contradictions
use exact integer linear combinations in the two possible diagrams. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y u v w z : V}
  {p q : V → ℤ} {a : ℤ}

theorem Tip.aggregate (t : Tip r y u v w z) (k : Packed r)
    (hp : ∀ i, 0 ≤ p i) (x : V) (e : r u v) :
    2 * weight p (crossInto r x (firstNeighbors r y)) +
    3 * charge r p x y {v} + charge r p x y {u,z} + 2 * charge r p x y {u,v,w} ≤
    12 * weight p (absent r x u) + 21 * weight p (absent r x v) +
    12 * weight p (absent r x w) + 54 * weight p (absent r x z) +
    18 * weight p (crossInto r x {z}) := by
  have cross (D) : crossInto r x D ⊆ incoming r x := filter_subset _ _
  have miss (i) : absent r x i ⊆ incoming r x := sdiff_subset
  rw [weighted_bits p (cross _),pays_sum,pays_sum,pays_sum,weighted_bits p (miss _),
    weighted_bits p (miss _),weighted_bits p (miss _),weighted_bits p (miss _),
    weighted_bits p (cross _)]
  simp only [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have g := mul_le_mul_of_nonneg_right (t.row k e (mem_incoming.mp hi)) (hp i)
  simpa only [add_mul,mul_assoc] using g

theorem Tip.no_extra (t : Tip r y u v w z) (h : Single r x y) (k : Packed r)
    (l : Levels r p q a) (e : ¬r u v) : False := by
  have first := h.total_cost k l
  have second := h.touched k l
  have bill := missed_twice_sum k (fun i => (l.left i).le) x y
  have singleton : uncovered r x {z} = absent r x z := by ext; simp
  have sum : (∑ j ∈ firstNeighbors r y, weight p (absent r x j)) =
      weight p (absent r x u) + (weight p (absent r x v) +
        (weight p (absent r x w) + weight p (absent r x z))) := by
    simp [t.cover,t.uv,different k.oriented t.uw,different k.oriented t.vw,
      different k.oriented t.wz,apart k.oriented t.uw t.wz,apart k.oriented t.vw t.wz]
  rw [sum,t.only_sink k,singleton] at bill
  have budget := t.budget h k l
  obtain ⟨b1,b2,b3,b4⟩ := t.equations h k l
  rw [ite_eq_right e] at b1
  have pos : 0 ≤ weight p (crossInto r x {z}) := sum_nonneg fun i _ => (l.left i).le
  have ng : 0 ≤ weight p (absent r x z) := sum_nonneg fun i _ => (l.left i).le
  obtain ⟨eq,lo,_,_⟩ := h.arithmetic k l
  have := l.pos
  omega

theorem Tip.extra (t : Tip r y u v w z) (h : Single r x y) (k : Packed r)
    (l : Levels r p q a) (e : r u v) : False := by
  have bill := t.aggregate k (fun i => (l.left i).le) x e
  have first := h.total_cost k l
  have c1 := h.charged k l (show ({v} : Finset V) ⊆ firstNeighbors r y by simp [t.cover])
  have c2 := h.charged k l (show ({u,z} : Finset V) ⊆ firstNeighbors r y by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;> simp [t.cover])
  have c3 := h.charged k l (show ({u,v,w} : Finset V) ⊆ firstNeighbors r y by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> simp [t.cover])
  have budget := t.budget h k l
  obtain ⟨b1,b2,b3,b4⟩ := t.equations h k l
  rw [ite_eq_left e] at b1
  obtain ⟨eq,lo,_,_⟩ := h.arithmetic k l
  have := l.pos
  have := l.left u
  have := l.left z
  omega

theorem Single.five_out (h : Single r x y) (k : Packed r) :
    5 ≤ (firstNeighbors r y).card := by
  by_contra! low
  have := h.four_out k
  obtain ⟨u,v,w,z,t⟩ := h.tip k (by omega)
  obtain ⟨p,q,a,l⟩ := k.reflects.levels
  by_cases e : r u v
  · exact t.extra h k l e
  exact t.no_extra h k l e

theorem Single.five_in (h : Single r x y) (k : Packed r) :
    5 ≤ (incoming r x).card := (h.flip k).five_out k.reverse

theorem Single.twelve (h : Single r x y) (k : Packed r) : 12 ≤ Fintype.card V := by
  have m := h.five_out k
  have n := h.five_in k
  have e : firstNeighbors r y = neutral r x := by ext i;rw [mem_firstNeighbors,h.targets k]
  rw [e] at m
  have p := Triangle.partition k.oriented x
  have := k.good.out x
  omega

end
end Triangle.Strict
