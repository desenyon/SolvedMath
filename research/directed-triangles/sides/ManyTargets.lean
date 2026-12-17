import TwoLayers

/-! If U has any sinks, at least two distinct cross targets
avoid all sinks in their closed out-neighborhoods. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y u : V}
  {p q : V → ℤ} {a : ℤ} {S : Finset V}

def Outside (r : V → V → Prop) (x y : V) (S : Finset V) (u : V) : Prop :=
  r y u ∧ (∃ i, r i x ∧ r i u) ∧ ∀ v ∈ S, u ≠ v ∧ ¬r u v

theorem Single.only_cost (h : Single r x y) (k : Packed r) (l : Levels r p q a)
    (only : ∀ w, Outside r x y S w → w = u)
    (low : weight p (uncovered r x S) + weight p (absent r x u) < weight p (incoming r x)) :
    5*excessL r p a x ≤ 10*weight p (uncovered r x S) + 4*weight p (absent r x u) := by
  classical
  let D := (incoming r x).filter (fun i => r i u)
  have bs : uncovered r x S ⊆ incoming r x := by
    intro i hi
    obtain ⟨_,_,ix,_⟩ := mem_uncovered.mp hi
    exact mem_incoming.mpr ix
  have sub : D ⊆ absent r x u := by
    intro i hi
    obtain ⟨e,f⟩ := mem_filter.mp hi
    exact mem_absent.mpr ⟨mem_incoming.mp e,k.oriented.asymmetric f⟩
  refine h.two_layers k l bs sub
    (fun _ hi => mem_incoming.mpr (mem_absent.mp hi).1) ?_ ?_ low
  · intro i ix w yw iw
    by_cases m : i ∈ uncovered r x S
    · exact .inl m
    have t : Outside r x y S w := by
      refine ⟨yw,⟨i,ix,iw⟩,?_⟩
      intro v hv
      have vi : r v i := Classical.byContradiction fun nv =>
        m (mem_uncovered.mpr ⟨v,hv,ix,nv⟩)
      exact ⟨fun e => k.oriented.asymmetric iw (e.symm ▸ vi),
        fun wv => k.free ⟨i,w,v,iw,wv,vi⟩⟩
    exact .inr (mem_filter.mpr ⟨mem_incoming.mpr ix,only w t ▸ iw⟩)
  intro i ix j hj ij
  exact mem_absent.mpr ⟨ix,fun ui => k.free ⟨i,j,u,ij,(mem_filter.mp hj).2,ui⟩⟩

theorem Single.sink_budget (h : Single r x y) (k : Packed r) (l : Levels r p q a)
    (ne : (sinks r y).Nonempty) :
    3*weight p (uncovered r x (sinks r y)) ≤
      lossU r p a x y - weight p (firstNeighbors r y) + weight p (sinks r y) := by
  have eq (v) (hv : v ∈ sinks r y) :
      3*weight p (absent r x v) =
        lossU r p a x y - weight p (firstNeighbors r y) + p v := by
    have z : localOut r y v = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      intro i hi
      exact (mem_sinks.mp hv).2 ⟨i,(mem_localOut.mp hi).symm⟩
    rw [h.balance k l (mem_sinks.mp hv).1,z]
    simp [weight]
  have sum := sum_congr (s₁ := sinks r y) rfl eq
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at sum
  have le := uncovered_le (fun i => (l.left i).le) r x (sinks r y)
  have one : (1:ℤ) ≤ (sinks r y).card := by have := card_pos.mpr ne;omega
  obtain ⟨e,_,g,_⟩ := h.arithmetic k l
  have ap := l.pos
  have c := mul_le_mul_of_nonpos_right one
    (show lossU r p a x y - weight p (firstNeighbors r y) ≤ 0 by omega)
  rw [one_mul] at c
  change _ = _ + weight p (sinks r y) at sum
  omega

theorem Single.no_unique (h : Single r x y) (k : Packed r)
    (ne : (sinks r y).Nonempty) (o : Outside r x y (sinks r y) u) :
    ∃ w, Outside r x y (sinks r y) w ∧ w ≠ u := by
  classical
  by_contra! only
  obtain ⟨p,q,a,l⟩ := k.reflects.levels
  have b := h.sink_budget k l ne
  have hp (i) := (l.left i).le
  have nn : 0 ≤ weight p (uncovered r x (sinks r y)) := sum_nonneg fun i _ => hp i
  have eq := h.balance k l o.1
  have sub : insert u (localOut r y u) ∪ sinks r y ⊆ firstNeighbors r y := by
    intro v hv
    rcases mem_union.mp hv with hv|hv
    · rcases mem_insert.mp hv with e|e
      · exact mem_firstNeighbors.mpr (e.symm ▸ o.1)
      exact mem_firstNeighbors.mpr (mem_localOut.mp e).2
    exact mem_firstNeighbors.mpr (mem_sinks.mp hv).1
  have dis : Disjoint (insert u (localOut r y u)) (sinks r y) := by
    apply disjoint_left.mpr
    intro v hv hs
    rcases mem_insert.mp hv with e|e
    · exact (o.2.2 v hs).1 e.symm
    exact (o.2.2 v hs).2 (mem_localOut.mp e).1
  have le := weight_mono hp sub
  have nv : u ∉ localOut r y u := fun e => k.oriented.loopless u (mem_localOut.mp e).1
  unfold weight at le
  rw [sum_union dis,sum_insert nv] at le
  change p u + weight p (localOut r y u) + weight p (sinks r y) ≤
    weight p (firstNeighbors r y) at le
  obtain ⟨e,_,g,t⟩ := h.arithmetic k l
  have ap := l.pos
  have pu := l.left u
  have low : weight p (uncovered r x (sinks r y)) + weight p (absent r x u) <
      weight p (incoming r x) := by omega
  have cost := h.only_cost k l only low
  omega

end
end Triangle.Strict
