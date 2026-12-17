import Backward

/-! A pair x→y with x's only successor y. Start a reverse wave
at y and an arbitrary subset of the successors of y, deleting x.
Track the portion in L and the portion still missing from U. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y : V}
  {p q : V → ℤ} {a : ℤ} {D : Finset V}

def approaching (r : V → V → Prop) (x y : V) (D : Finset V) (n : ℕ) :=
  wave (rev r) {x} (insert y D) n

def sourcesAt (r : V → V → Prop) (x y : V) (D : Finset V) (n : ℕ) :=
  incoming r x ∩ approaching r x y D n

def remainingAt (r : V → V → Prop) (x y : V) (D : Finset V) (n : ℕ) :=
  firstNeighbors r y \ approaching r x y D n

theorem Single.starts (h : Single r x y) (k : Packed r) (sub : D ⊆ firstNeighbors r y) :
    Disjoint (insert y D) ({x} : Finset V) := by
  have e : y ≠ x := (different k.oriented h.edge).symm
  have n : x ∉ D := fun hx => k.oriented.asymmetric h.edge (mem_firstNeighbors.mp (sub hx))
  simp [disjoint_singleton_right,n,e.symm]

theorem Single.partition_wave (h : Single r x y) (k : Packed r) (sub : D ⊆ firstNeighbors r y)
    (p : V → ℤ) (a : ℤ) (n : ℕ) :
    surplus p a {x} (approaching r x y D n) =
      excessL r p a x + weight p (sourcesAt r x y D n) - weight p (remainingAt r x y D n) := by
  let A := approaching r x y D n
  let U := firstNeighbors r y
  let L := incoming r x
  have yA : y ∈ A := wave_start (rev r) {x} (insert y D) n (mem_insert_self _ _)
  have nx : x ∉ A := fun e => disjoint_left.mp
    (wave_avoids (rev r) (h.starts k sub) n) e (mem_singleton_self _)
  have eq : A = insert y ((L ∩ A) ∪ (U ∩ A)) := by
    ext v
    simp only [mem_insert,mem_union,mem_inter]
    constructor
    · intro hv
      by_cases vy : v = y
      · exact .inl vy
      rcases h.split k v (fun e => nx (e ▸ hv)) vy with e|e
      · exact .inr (.inl ⟨mem_incoming.mpr e,hv⟩)
      exact .inr (.inr ⟨mem_firstNeighbors.mpr e,hv⟩)
    rintro (rfl|⟨_,hv⟩|⟨_,hv⟩) <;> assumption
  have dy : y ∉ (L ∩ A) ∪ (U ∩ A) := by
    intro m
    rcases mem_union.mp m with hi|hi
    · exact k.oriented.asymmetric h.edge (mem_incoming.mp (mem_inter.mp hi).1)
    exact k.oriented.loopless _ (mem_firstNeighbors.mp (mem_inter.mp hi).1)
  have dis : Disjoint (L ∩ A) (U ∩ A) := by
    refine disjoint_left.mpr ?_
    intro i il iu
    exact k.free ⟨x,y,i,h.edge,mem_firstNeighbors.mp (mem_inter.mp iu).1,
      mem_incoming.mp (mem_inter.mp il).1⟩
  have sum : weight p A = p y + (weight p (L ∩ A) + weight p (U ∩ A)) := by
    unfold weight
    conv => lhs; rw [eq,sum_insert dy,sum_union dis]
  have rest : weight p (U \ A) + weight p (U ∩ A) = weight p U := by
    have m := weight_diff p (inter_subset_left : U ∩ A ⊆ U)
    have t : U \ (U ∩ A) = U \ A := by ext i; simp
    rwa [t] at m
  have all := h.sides k p
  have one : weight p {x} = p x := sum_singleton _ _
  change weight p A + a - 2 * weight p {x} =
    (∑ i, p i) + a - 3*p x - weight p L + weight p (L ∩ A) - weight p (U \ A)
  change p x + p y + weight p L + weight p U = _ at all
  omega

theorem proper_wave (n : ℕ)
    (ne : sourcesAt r x y D n ≠ incoming r x) (k : Packed r) :
    approaching r x y D n ∪ {x} ≠ univ := by
  intro e
  apply ne
  refine inter_eq_left.mpr ?_
  intro i hi
  have m : i ∈ approaching r x y D n ∪ {x} := by rw [e];simp
  rcases mem_union.mp m with mi|mi
  · exact mi
  exact (different k.oriented (mem_incoming.mp hi) (mem_singleton.mp mi)).elim

end
end Triangle.Strict
