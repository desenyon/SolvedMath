import Reweight

/-! Three consequences for groups of sources, sets of targets,
and the induced graph after discarding all sources to other targets. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y i : V}
  {p q : V → ℤ} {a : ℤ} {S D : Finset V}

def discard (r : V → V → Prop) (x y : V) (D : Finset V) :=
  crossInto r x (firstNeighbors r y \ D)

def kept (r : V → V → Prop) (x y : V) (D : Finset V) :=
  incoming r x \ discard r x y D

theorem kept_sub : kept r x y D ⊆ incoming r x := sdiff_subset

theorem discard_sub : discard r x y D ⊆ incoming r x := filter_subset _ _

theorem outside_kept : incoming r x \ kept r x y D = discard r x y D := by
  ext j
  simp only [kept,mem_sdiff]
  have h : j ∈ discard r x y D → j ∈ incoming r x := fun hj => discard_sub hj
  tauto

theorem kept_edges (d : D ⊆ firstNeighbors r y) (hi : i ∈ kept r x y D) :
    portion r (firstNeighbors r y) i = portion r D i := by
  obtain ⟨ix,no⟩ := mem_sdiff.mp hi
  ext v
  rw [mem_portion,mem_portion]
  refine ⟨fun e => ⟨?_,e.2⟩,fun e => ⟨d e.1,e.2⟩⟩
  by_contra n
  exact no (mem_filter.mpr ⟨ix,v,mem_sdiff.mpr ⟨e.1,n⟩,e.2⟩)

theorem Single.selection (h : Single r x y) (k : Packed r) (l : Levels r p q a)
    (s : S ⊆ incoming r x) (ne : S.Nonempty) :
    ∃ i ∈ S, excessL r p a x + weight p (incoming r x \ S) ≤
      3*weight p (portion r (firstNeighbors r y) i) +
      3*weight p (permitted r y (incoming r x \ S) i) := by
  have n : (S ∪ ∅).Nonempty := by simpa using ne
  have g := h.reweight k l s (empty_subset _) n (fun i => (l.left i).le)
  simpa [portion,weight] using g

theorem Single.loose_selection (h : Single r x y) (k : Packed r) (l : Levels r p q a)
    (s : S ⊆ incoming r x) (ne : S.Nonempty) :
    ∃ i ∈ S, excessL r p a x ≤
      3*weight p (portion r (firstNeighbors r y) i) + 2*weight p (incoming r x \ S) := by
  obtain ⟨i,m,e⟩ := h.selection k l s ne
  have sub : permitted r y (incoming r x \ S) i ⊆ incoming r x \ S := filter_subset _ _
  have := weight_mono (fun i => (l.left i).le) sub
  exact ⟨i,m,by omega⟩

theorem Single.bypass_set (h : Single r x y) (k : Packed r) (l : Levels r p q a)
    (d : D ⊆ firstNeighbors r y) :
    excessL r p a x ≤ 3*weight p D + 2*weight p (discard r x y D) := by
  have hp (i) := (l.left i).le
  by_cases n : (kept r x y D).Nonempty
  · obtain ⟨i,hi,b⟩ := h.loose_selection k l kept_sub n
    rw [outside_kept,kept_edges d hi] at b
    have sub : portion r D i ⊆ D := filter_subset _ _
    have := weight_mono hp sub
    omega
  have empty := not_nonempty_iff_eq_empty.mp n
  have t := outside_kept (r := r) (x := x) (y := y) (D := D)
  rw [empty,sdiff_empty] at t
  obtain ⟨_,_,g,e⟩ := h.arithmetic k l
  have u : 0 ≤ weight p (firstNeighbors r y) := sum_nonneg fun i _ => hp i
  have v : 0 ≤ weight p D := sum_nonneg fun i _ => hp i
  rw [← t]
  omega

theorem Single.retain (h : Single r x y) (k : Packed r) (l : Levels r p q a)
    (d : D ⊆ firstNeighbors r y) (ne : D.Nonempty) :
    excessL r p a x ≤ weight p D + 2*weight p (discard r x y D) ∨
    ∃ u ∈ D, 3*(weight p (portion r (kept r x y D) u) + weight p (portion r D u)) + p u ≤
      weight p (incoming r x) - weight p (discard r x y D) + weight p D := by
  have n : (kept r x y D ∪ D).Nonempty := ne.mono subset_union_right
  have hp (i) := (l.left i).le
  rcases h.reweight k l kept_sub d n hp with ⟨i,hi,b⟩|⟨i,hi,b⟩
  · left
    rw [outside_kept,kept_edges d hi] at b
    have sub : permitted r y (discard r x y D) i ⊆ discard r x y D := filter_subset _ _
    have := weight_mono hp sub
    omega
  have eq : weight p (kept r x y D) + weight p (discard r x y D) = weight p (incoming r x) :=
    weight_diff p discard_sub
  exact .inr ⟨i,hi,by omega⟩

end
end Triangle.Strict
