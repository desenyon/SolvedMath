import Shortfall

/-! Lower an excessively heavy coordinate without breaking any of the
simultaneous inequalities. The loss on removing the successors from
a test set is at most twice their mass. -/
open Finset
namespace Triangle.Expansion
noncomputable section
variable {V : Type*} {r : V → V → Prop} {T D : Finset V} {q : V → ℤ}
  {x z : V} (h : Expansion r T q)
include h

theorem reserve (hs : D ⊆ T) (hz : ∀ u ∈ D, r u z) (hx : x ∈ entering r T D) :
    (∑ v ∈ D, q v) + q x ≤
      (∑ v ∈ entering r T D, q v) + 2 * ∑ v ∈ rightRows r T x, q v := by
  classical
  let O := rightRows r T x
  let B := D \ O
  let U := (entering r T D).erase x
  have sub : entering r T B ⊆ U ∪ O := by
    intro v hv
    obtain ⟨hv,hn,u,hu,e⟩ := mem_entering.mp hv
    obtain ⟨hd,ho⟩ := mem_sdiff.mp hu
    by_cases a : v ∈ O
    · exact mem_union_right _ a
    have ne : v ≠ x := by
      rintro rfl
      exact ho (mem_right.mpr ⟨hs hd,e⟩)
    exact mem_union_left _ (mem_erase.mpr ⟨ne,mem_entering.mpr
      ⟨hv,fun k => hn (mem_sdiff.mpr ⟨k,a⟩),u,hd,e⟩⟩)
  have comp (A S : Finset V) (ht : S ⊆ T) (ha : A ⊆ S ∪ O) :
      ∑ a ∈ A, q a ≤ (∑ a ∈ S, q a) + ∑ a ∈ O, q a := by
    have hp (v) (hv : v ∈ S ∪ O) : 0 ≤ q v :=
      (h.pos v ((mem_union.mp hv).elim (fun k => ht k) (fun k => (mem_right.mp k).1))).le
    have s := sum_le_sum_of_subset_of_nonneg ha (fun _ k _ => hp _ k)
    have p := sum_nonneg (f := q) (s := S ∩ O) (fun _ k =>
      (h.pos _ (ht (mem_inter.mp k).1)).le)
    have k : (∑ v ∈ S ∪ O, q v) + (∑ v ∈ S ∩ O, q v) = (∑ v ∈ S, q v) + ∑ v ∈ O, q v := sum_union_inter
    omega
  have b := comp D B (sdiff_subset.trans hs) (by
    intro v hv
    by_cases k : v ∈ O
    · exact mem_union_right _ k
    exact mem_union_left _ (mem_sdiff.mpr ⟨hv,k⟩))
  have c := comp _ U (fun _ k => (mem_entering.mp (mem_erase.mp k).2).1) sub
  have e := h.bound z B (sdiff_subset.trans hs) (fun _ k => hz _ (mem_sdiff.mp k).1)
  have f : (∑ v ∈ U, q v) = (∑ v ∈ entering r T D, q v) - q x := sum_erase_eq_sub hx
  change _ ≤ _ + 2 * ∑ v ∈ O, q v
  omega

theorem decrease [DecidableEq V] (hx : 1 < q x)
    (hb : 2 * (∑ v ∈ rightRows r T x, q v) < q x) :
    Expansion r T (fun v => q v - if v = x then 1 else 0) := by
  classical
  refine ⟨?_,?_⟩
  · intro v hv
    split
    · subst v;omega
    simpa using h.pos v hv
  intro z D hs hz
  rw [sum_sub_distrib,sum_sub_distrib,sum_ite_eq',sum_ite_eq']
  by_cases he : x ∈ entering r T D
  · have := h.reserve hs hz he
    rw [ite_eq_left he]
    split <;> omega
  rw [ite_eq_right he]
  have := h.bound z D hs hz
  split <;> omega

end
end Triangle.Expansion
