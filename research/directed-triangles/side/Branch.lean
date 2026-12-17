import Constraints

/-! Visiting a compression branch is justified by the vertex replacement
theorem. With two alternate target sets, the larger weight need not
be known. The proof visits both choices. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict.Five
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop}
  {x y : V} {p q : V → ℤ} {a : ℤ} {g : Diagram}

def fits (m : Mask) (d : Word) := confined d m
def fitsEither (m n : Mask) (d : Word) := fits m d || fits n d
def together (m n : Mask) : Mask := fun i => m i || n i

namespace Problem
variable (b : Problem r x y p q a g)

theorem in_mask {v : V} {m : Mask} (h : fits m (b.word v)) :
    portion r (firstNeighbors r y) v ⊆ b.targets m := by
  intro j hj
  obtain ⟨yj,vj⟩ := mem_portion.mp hj
  obtain ⟨i,rfl⟩ := (b.onto j).mp (mem_firstNeighbors.mp yj)
  rw [fits,confined,every_iff] at h
  have t := h i
  rw [(b.sends_iff i v).mpr vj] at t
  exact (b.label_in m i).mpr (by simpa using t)

theorem group_out (s : Word → Bool) :
    b.group (fun d => !s d) = incoming r x \ b.group s := by
  ext v
  simp only [group,mem_filter,mem_sdiff,Bool.not_eq_true',← Bool.not_eq_true]
  tauto

theorem group_common (m : Mask) (s : Word → Bool) :
    b.group (fun d => s d && !misses d m) = commonReceivers r (b.group s) (b.targets m) := by
  ext v
  simp only [group,mem_filter,commonReceivers,Bool.and_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,b.miss_eq,not_exists,not_and,not_not,and_assoc]

theorem common (m : Mask) (s : Word → Bool)
    (e : 3*weight p (commonReceivers r (b.group s) (b.targets m)) ≤ weight p (b.group s)) :
    b.Holds (commonRow m s) := by
  simp only [Holds,commonRow,val_sub,val_times,val_region,b.group_common]
  omega

theorem price (m : Mask) (s : Word → Bool)
    (e : excessL r p a x ≤ weight p (b.targets m) + 2*weight p (incoming r x \ b.group s)) :
    b.Holds (costRow m s) := by
  simp only [Holds,costRow,val_sub,val_times,val_excess,val_units,val_region,b.group_out]
  omega

theorem merge (m : Mask) :
    b.Holds (commonRow m (fits m)) ∨ b.Holds (costRow m (fits m)) := by
  have cover (v) (hv : v ∈ b.group (fits m)) : portion r (firstNeighbors r y) v ⊆ b.targets m :=
    b.in_mask (mem_filter.mp hv).2
  have cap (v) (hv : v ∈ b.group (fits m)) :
      weight p (portion r (firstNeighbors r y) v) ≤ weight p (b.targets m) :=
    weight_mono (fun i => (b.lev.left i).le) (cover v hv)
  exact (b.one.compress b.pack b.lev (filter_subset _ _) cover cap).symm.imp
    (b.common _ _) (b.price _ _)

theorem splitMerge (m n : Mask) :
    b.Holds (commonRow (together m n) (fitsEither m n)) ∨
    b.Holds (costRow m (fitsEither m n)) ∨ b.Holds (costRow n (fitsEither m n)) := by
  let S := b.group (fitsEither m n)
  have both : b.targets (together m n) = b.targets m ∪ b.targets n := by
    ext i
    simp only [b.mem_targets,together,Bool.or_eq_true,mem_union]
    simp only [or_and_right,exists_or]
  have alt (v) (hv : v ∈ S) : portion r (firstNeighbors r y) v ⊆ b.targets m ∨
      portion r (firstNeighbors r y) v ⊆ b.targets n := by
    have e := (mem_filter.mp hv).2
    rw [fitsEither,Bool.or_eq_true] at e
    exact e.imp b.in_mask b.in_mask
  have cover (v) (hv : v ∈ S) : portion r (firstNeighbors r y) v ⊆ b.targets (together m n) := by
    rw [both]
    exact (alt v hv).elim (fun x => x.trans subset_union_left) (fun x => x.trans subset_union_right)
  have hp (i) := (b.lev.left i).le
  have cap (v) (hv : v ∈ S) : weight p (portion r (firstNeighbors r y) v) ≤
      max (weight p (b.targets m)) (weight p (b.targets n)) := by
    rcases alt v hv with e|e
    · exact (weight_mono hp e).trans (le_max_left _ _)
    exact (weight_mono hp e).trans (le_max_right _ _)
  rcases b.one.compress b.pack b.lev (filter_subset _ _) cover cap with e|e
  · right
    rcases le_total (weight p (b.targets m)) (weight p (b.targets n)) with h|h
    · rw [max_eq_right h] at e
      exact .inr (b.price _ _ e)
    rw [max_eq_left h] at e
    exact .inl (b.price _ _ e)
  exact .inl (b.common _ _ e)

end Problem
end
end Triangle.Strict.Five
