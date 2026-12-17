import Density

/-! Without a transitive triple, a successor's whole out-neighborhood
is neutral to its predecessor. The resulting lower bound on the
weighted edge count exceeds Mantel's upper bound. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] {r : V → V → Prop} {p : V → ℤ}

theorem disjoint_estimate (hr : IsOriented r) (ht : ¬HasTriangle r)
    (hn : ¬HasShortcut r univ) (hp : ∀ v, 0 < p v)
    (he : ∀ v, 0 < evalRow r p v) (x : V) :
    (∑ u, p u) + 3*massOut (rev r) p x < 7*massOut r p x := by
  classical
  have hf : Feasible r := ⟨p,hp,he⟩
  obtain ⟨y,hy⟩ := card_pos.mp (hf.out x)
  have xy := mem_firstNeighbors.mp hy
  have es : firstNeighbors r y ⊆ neutral r x := by
    intro v hv
    have e := mem_firstNeighbors.mp hv
    exact (two_steps hr ht xy e).resolve_left
      (fun h => hn ⟨x,mem_univ _,y,mem_univ _,v,mem_univ _,xy,e,h⟩)
  have le := sum_le_sum_of_subset_of_nonneg es (f := p) (fun u _ _ => (hp u).le)
  have b := single_le_sum (f := p) (fun u _ => (hp u).le) hy
  have e := triple_score hr x p
  have hx := he x
  have hy := he y
  rw [formula,formula] at e
  rw [formula] at hx hy
  unfold score at e
  unfold massOut
  omega

theorem shortcut [Nonempty V] (hr : IsOriented r) (ht : ¬HasTriangle r) (hf : Feasible r) :
    HasShortcut r univ := by
  classical
  by_contra hn
  obtain ⟨p,hp,he⟩ := hf
  have l : (∑ v, p v * ((∑ u, p u) + 3*massOut (rev r) p v)) <
      ∑ v, p v * (7*massOut r p v) :=
    sum_lt_sum_of_nonempty univ_nonempty fun v _ =>
      mul_lt_mul_of_pos_left (disjoint_estimate hr ht hn hp he v) (hp v)
  simp only [mul_add,mul_left_comm (p _) (3:ℤ),mul_left_comm (p _) (7:ℤ),
    sum_add_distrib,← sum_mul,← mul_sum] at l
  have m := mantel hr ht hn hp
  rw [sq] at m
  have t := weighted_count r p
  omega

end
end Triangle.Strict
