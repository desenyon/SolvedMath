import ThresholdSum
import Compression

/-! The outgoing weight into U has a lower tail estimate at every
threshold. Compression strengthens it when more than a third of the
weight of L receives from all of U. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y : V}
  {p q : V → ℤ} {a b : ℤ} {S : Finset V}

def loadU (r : V → V → Prop) (p : V → ℤ) (y i : V) :=
  weight p (portion r (firstNeighbors r y) i)

def allReceive (r : V → V → Prop) (x y : V) :=
  commonReceivers r (incoming r x) (firstNeighbors r y)

theorem receive_complement (r : V → V → Prop) (x y : V) :
    allReceive r x y = incoming r x \ uncovered r x (firstNeighbors r y) := by
  ext i
  simp only [allReceive,commonReceivers,mem_filter,mem_sdiff,mem_uncovered,mem_incoming]
  constructor
  · rintro ⟨ix,g⟩
    exact ⟨ix,fun ⟨u,hu,_,n⟩ => n (g u hu)⟩
  rintro ⟨ix,no⟩
  exact ⟨ix,fun u hu => Classical.byContradiction fun n => no ⟨u,hu,ix,n⟩⟩

theorem Single.excess_pos (h : Single r x y) (k : Packed r) (l : Levels r p q a) :
    0 < excessL r p a x := by
  obtain ⟨e,s,_,_⟩ := h.arithmetic k l
  have := l.pos
  omega

theorem Single.tail_three (h : Single r x y) (k : Packed r) (l : Levels r p q a)
    (hb : 0 ≤ b) :
    excessL r p a x ≤ b + 2*weight p (above (incoming r x) (fun i => 3*loadU r p y i) b) := by
  let B := above (incoming r x) (fun i => 3*loadU r p y i) b
  let S := incoming r x \ B
  have sub : B ⊆ incoming r x := filter_subset _ _
  have eq : incoming r x \ S = B := by
    ext j
    simp only [S,mem_sdiff]
    have : j ∈ B → j ∈ incoming r x := fun m => sub m
    tauto
  change excessL r p a x ≤ b + 2*weight p B
  by_cases ne : S.Nonempty
  · obtain ⟨i,hi,t⟩ := h.loose_selection k l (S := S) sdiff_subset ne
    have le : 3*loadU r p y i ≤ b := le_of_not_gt fun e =>
      (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,e⟩)
    rw [eq] at t
    exact t.trans (add_le_add_left le _)
  rw [not_nonempty_iff_eq_empty.mp ne,sdiff_empty] at eq
  obtain ⟨_,_,g,t⟩ := h.arithmetic k l
  have := h.excess_pos k l
  rw [← eq]
  omega

theorem Single.tail_one (h : Single r x y) (k : Packed r) (l : Levels r p q a)
    (hb : 0 ≤ b) :
    excessL r p a x ≤ b + 2*weight p (above (incoming r x) (loadU r p y) b) ∨
    3*weight p (allReceive r x y) + weight p (above (incoming r x) (loadU r p y) b) ≤
      weight p (incoming r x) := by
  let B := above (incoming r x) (loadU r p y) b
  let S := incoming r x \ B
  have sub : B ⊆ incoming r x := filter_subset _ _
  have eq : incoming r x \ S = B := by
    ext j
    simp only [S,mem_sdiff]
    have : j ∈ B → j ∈ incoming r x := fun m => sub m
    tauto
  have cap (i) (hi : i ∈ S) : weight p (portion r (firstNeighbors r y) i) ≤ b :=
    le_of_not_gt fun e => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,e⟩)
  have cover (i) (_ : i ∈ S) : portion r (firstNeighbors r y) i ⊆ firstNeighbors r y :=
    filter_subset _ _
  have keep : allReceive r x y ⊆ commonReceivers r S (firstNeighbors r y) := by
    intro i hi
    obtain ⟨ix,rec⟩ := mem_filter.mp hi
    have z : portion r (firstNeighbors r y) i = ∅ :=
      eq_empty_of_forall_notMem fun u m => k.oriented.asymmetric (mem_portion.mp m).2
        (rec u (mem_portion.mp m).1)
    have f : loadU r p y i = 0 := by simp [loadU,z,weight]
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ix,fun e => (not_lt.mpr (f.trans_le hb))
      (mem_filter.mp e).2⟩,rec⟩
  rcases h.compress k l (S := S) sdiff_subset cover cap with e|e
  · rw [eq] at e
    exact .inl e
  have t : weight p S + weight p B = weight p (incoming r x) := weight_diff p sub
  have m := weight_mono (fun i => (l.left i).le) keep
  right
  change 3*weight p (allReceive r x y) + weight p B ≤ _
  omega

end
end Triangle.Strict
