import CoverCost

/-! Sum the exact level equations on a guarding set. Every such
set in U must have a quantitatively large internal outflow. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y : V}
  {p q : V → ℤ} {a : ℤ} {S : Finset V}

open scoped Classical in
def localOut (r : V → V → Prop) (y v : V) := firstNeighbors r v ∩ firstNeighbors r y

@[simp] theorem mem_localOut {i v : V} :
    i ∈ localOut r y v ↔ r v i ∧ r y i := by simp [localOut]

theorem Single.balance (h : Single r x y) (k : Packed r) (l : Levels r p q a)
    {v : V} (yv : r y v) :
    3*weight p (absent r x v) = lossU r p a x y - weight p (firstNeighbors r y)
      + p v + 3*weight p (localOut r y v) := by
  classical
  have eq : firstNeighbors r v ∪ incoming r x = localOut r y v ∪ incoming r x := by
    ext i
    simp only [mem_union,mem_firstNeighbors,mem_localOut,mem_incoming]
    constructor
    · rintro (vi|ix)
      · have ix : i ≠ x := by
          rintro rfl
          exact k.free ⟨_,y,v,h.edge,yv,vi⟩
        have iy : i ≠ y := by rintro rfl;exact k.oriented.asymmetric yv vi
        exact (h.split k i ix iy).symm.imp_left (fun e => ⟨vi,e⟩)
      exact .inr ix
    rintro (⟨vi,_⟩|ix)
    · exact .inl vi
    exact .inr ix
  have d : Disjoint (localOut r y v) (incoming r x) :=
    disjoint_left.mpr fun i hi hx => k.free ⟨x,y,i,h.edge,(mem_localOut.mp hi).2,mem_incoming.mp hx⟩
  have e : firstNeighbors r v ∪ absent r x v = firstNeighbors r v ∪ incoming r x := by
    ext i;simp only [mem_union,mem_firstNeighbors,mem_absent,mem_incoming];tauto
  have f : Disjoint (firstNeighbors r v) (absent r x v) :=
    disjoint_left.mpr fun _ hi hx => (mem_absent.mp hx).2 (mem_firstNeighbors.mp hi)
  have t : weight p (firstNeighbors r v) + weight p (absent r x v) =
      weight p (localOut r y v) + weight p (incoming r x) := by
    unfold weight
    rw [← sum_union f,e,eq,sum_union d]
  have out := l.out v
  rw [formula] at out
  unfold lossU weight at *
  omega

theorem Single.outflow (h : Single r x y) (k : Packed r) (l : Levels r p q a)
    (sub : S ⊆ firstNeighbors r y) (hc : Guards r x y S) :
    excessL r p a x + 8*a + 2*weight p (firstNeighbors r y) ≤
      2*weight p S + 6*∑ v ∈ S, weight p (localOut r y v) := by
  obtain ⟨eq,n,le,_⟩ := h.arithmetic k l
  have t := h.guard_cost k l hc
  have ap := l.pos
  have ne : S.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at t
    omega
  have b := sum_congr (s₁ := S) rfl
    (fun v hv => h.balance k l (mem_firstNeighbors.mp (sub hv)))
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at b
  have one : (1:ℤ) ≤ S.card := by have := card_pos.mpr ne;omega
  have c := mul_le_mul_of_nonpos_right one
    (show lossU r p a x y - weight p (firstNeighbors r y) ≤ 0 by omega)
  rw [one_mul] at c
  change 3*(∑ v ∈ S, weight p (absent r x v)) = _ + weight p S + _ at b
  omega

end
end Triangle.Strict
