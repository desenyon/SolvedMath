import Descent.Travel

/-! Counting predecessors and successors, and the source of each
predecessor tournament. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} {T U : Finset V} {r : V → V → Prop}
  {x y p : V}

theorem count_arcs (r : V → V → Prop) (T U : Finset V) :
    ∑ v ∈ U, (leftRows r T v).card = ∑ v ∈ T, (rightRows r U v).card := by
  classical
  simpa only [sum_boole,Nat.cast_id,leftRows,rightRows] using
    (sum_comm (s := U) (t := T) (f := fun y x => if r x y then (1 : ℕ) else 0))

variable [Fintype V]

theorem split_rows (hr : IsOriented r) (hx : x ∈ T) :
    (leftRows r T x).card + (rightRows r T x).card + (absent r T x).card + 1 = T.card := by
  classical
  have he : leftRows r T x ∪ rightRows r T x ∪ absent r T x ∪ {x} = T := by
    ext v
    simp only [mem_union,mem_left,mem_right,mem_absent,mem_neutral,mem_singleton]
    grind
  have h₁ : Disjoint (leftRows r T x) (rightRows r T x) := disjoint_left.mpr
    fun _ h k => hr.asymmetric (mem_left.mp h).2 (mem_right.mp k).2
  have h₂ : Disjoint (leftRows r T x ∪ rightRows r T x) (absent r T x) := by
    apply disjoint_left.mpr
    intro v hv hav
    obtain ⟨_,h₁,h₂⟩ := mem_neutral.mp (mem_absent.mp hav).2
    exact (mem_union.mp hv).elim (fun h => h₁ (mem_left.mp h).2) (fun h => h₂ (mem_right.mp h).2)
  have h₃ : Disjoint (leftRows r T x ∪ rightRows r T x ∪ absent r T x) {x} := by
    simp [hr.loopless]
  simpa only [card_union_of_disjoint h₃,card_union_of_disjoint h₂,card_union_of_disjoint h₁,
    card_singleton] using congrArg Finset.card he

namespace Wheel
variable (h : Wheel r T)
include h

theorem source (hx : x ∈ T) : ∃ p, First r (leftRows r T x) p := by
  obtain ⟨p,hp,e⟩ := h.cover x hx
  exact (h.before x hx).source h.hr h.ht ⟨p,mem_left.mpr ⟨hp,e⟩⟩

omit h [Fintype V] in
theorem exchange_sub [DecidableEq V] (hx : x ∈ T) (hp : First r (leftRows r T x) p) :
    insert x ((leftRows r T x).erase p) ⊆ rightRows r T p := by
  apply insert_subset (mem_right.mpr ⟨hx,(mem_left.mp hp.1).2⟩)
  intro v hv
  obtain ⟨hne,hm⟩ := mem_erase.mp hv
  exact mem_right.mpr ⟨(mem_left.mp hm).1,hp.2 v hm hne⟩

theorem regular (hx : x ∈ T) : (leftRows r T x).card = (rightRows r T x).card := by
  classical
  have le (v : V) (hv : v ∈ T) : (leftRows r T v).card ≤ (rightRows r T v).card := by
    obtain ⟨a,ha⟩ := h.source hv
    have hs := card_le_card (exchange_sub hv ha)
    rw [card_insert_of_notMem (by simp [h.hr.loopless]),card_erase_add_one ha.1,
      h.out_eq (mem_left.mp ha.1).1 hv] at hs
    exact hs
  exact (sum_eq_sum_iff_of_le le).mp (count_arcs r T T) x hx

theorem exchange [DecidableEq V] (hx : x ∈ T) (hp : First r (leftRows r T x) p) :
    rightRows r T p = insert x ((leftRows r T x).erase p) := by
  symm
  apply eq_of_subset_of_card_le (exchange_sub hx hp)
  rw [card_insert_of_notMem (by simp [h.hr.loopless]),card_erase_add_one hp.1,
    h.out_eq (mem_left.mp hp.1).1 hx,h.regular hx]

end Wheel
end
end Triangle
