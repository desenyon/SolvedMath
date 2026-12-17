import Triangle.Columns
/-! A double column cannot receive from opposite vertices of the cycle.
The single columns split into four classes of equal size. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {d : ℕ}
  {a b c e x y : V} {H : Finset V}

open scoped Classical in
def singles (r : V → V → Prop) (H : Finset V) (a : V) := firstNeighbors r a \ H

@[simp] theorem mem_singles : x ∈ singles r H a ↔ r a x ∧ x ∉ H := by
  simp [singles]

theorem bit_singles (hn : x ∉ H) (a : V) : bit (singles r H a) x = mark r a x := by
  rw [← bit_first]
  by_cases h : r a x <;> simp [bit,hn,h,mem_singles,mem_firstNeighbors]

namespace Frame
variable (f : Frame r d a b c e H)
include f

theorem rotate : Frame r d b c e a H := by
  refine ⟨f.hr,f.ht,f.cycle.rotate,f.mindeg,f.rb,f.rc,f.re,f.ra,f.size,f.pos,?_⟩
  intro x
  have := f.cols x
  constructor <;> omega

theorem single_eq (hx : x ∉ H) : blank r a x = mark r b x := by
  have h := f.cols x
  simp only [bit, ite_eq_right hx, add_zero] at h
  have ha := bounds r a x
  have hb := bounds r b x
  have hc := bounds r c x
  have he := bounds r e x
  have s₁ := step f.hr f.ht f.cycle.ab x
  have s₂ := step f.hr f.ht f.cycle.bc x
  have s₃ := step f.hr f.ht f.cycle.ce x
  have s₄ := step f.hr f.ht f.cycle.ea x
  omega

theorem full (hx : x ∈ H) : mark r a x + blank r a x = 1 := by
  have h := f.cols x
  simp only [bit, ite_eq_left hx] at h
  have ha := bounds r a x
  have hb := bounds r b x
  have hc := bounds r c x
  have he := bounds r e x
  omega

/-- From a double column to a single column, the two senders of the
source are exactly the unique sender of the target and its predecessor. -/
theorem cross (hx : x ∈ H) (hy : y ∉ H) (hxy : r x y) :
    mark r a x = mark r a y + mark r b y := by
  have h (v : V) : mark r v x ≤ mark r v y + blank r v y := by
    by_cases hv : r v x
    · rw [marked.mpr hv]
      have s := bounds r v y
      rcases two_steps f.hr f.ht hv hxy with h | h
      · rw [marked.mpr h]; omega
      · have : blank r v y = 1 := by simp [blank,h]
        omega
    rw [missed.mpr hv]
    have := bounds r v y
    omega
  have hx' := f.cols x
  have hy' := f.cols y
  simp only [bit, ite_eq_left hx, ite_eq_right hy] at hx' hy'
  have ha := h a
  have hb := h b
  have hc := h c
  have he := h e
  have := f.single_eq hy
  omega

theorem opposite (hx : x ∈ H) : mark r a x + mark r c x = 1 := by
  have hn : ¬ firstNeighbors r x ⊆ H := by
    intro h
    have k := eq_of_subset_of_card_le h (f.size.le.trans (f.mindeg x))
    exact f.hr.loopless x (mem_firstNeighbors.mp (k.symm ▸ hx))
  obtain ⟨y, hy, hy'⟩ := not_subset.mp hn
  have hxy := mem_firstNeighbors.mp hy
  have ha := f.cross hx hy' hxy
  have hc := f.rotate.rotate.cross hx hy' hxy
  have h := (f.cols y).1
  simp only [bit, ite_eq_right hy'] at h
  omega

theorem adjacent_count :
    (singles r H a).card + (singles r H b).card = d := by
  have h (x : V) : mark r a x + blank r a x =
      bit (singles r H a) x + bit (singles r H b) x + bit H x := by
    by_cases hx : x ∈ H
    · rw [f.full hx]
      simp [bit,hx,mem_singles]
    rw [bit_singles hx,bit_singles hx,f.single_eq hx]
    simp [bit,hx]
  have heq := sum_congr (s₁ := univ) rfl (fun x _ => h x)
  simp only [sum_add_distrib,total_mark,total_blank,total,f.ra.1,f.ra.2,f.size] at heq
  omega

theorem opposite_count :
    (singles r H a).card + (singles r H c).card = d := by
  have h (x : V) : mark r a x + mark r c x =
      bit (singles r H a) x + bit (singles r H c) x + bit H x := by
    by_cases hx : x ∈ H
    · rw [f.opposite hx]
      simp [bit,hx,mem_singles]
    rw [bit_singles hx,bit_singles hx]
    simp [bit,hx]
  have heq := sum_congr (s₁ := univ) rfl (fun x _ => h x)
  simp only [sum_add_distrib,total_mark,total,f.ra.1,f.rc.1,f.size] at heq
  omega

theorem half : 2 * (singles r H a).card = d := by
  have := f.adjacent_count
  have := f.rotate.adjacent_count
  have := f.opposite_count
  omega

end Frame
end
end Triangle
