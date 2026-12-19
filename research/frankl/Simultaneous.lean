import Blocked

/-! Choose all partners just once. The original row weights then
give a fractional cover by sets of simultaneous additions. -/
open Finset
namespace Frankl.Cube
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {d : ℕ} {x z : V} {i : X} {g : V → V} {D : Finset V}

theorem blocked_mid (b : Failure r w) (hx : x ∈ ground r) (hz : z ∈ kept r x)
    (a : i ∈ blocked r x z) (p : 0 < w i) : i ∈ starts r (middle r w) x := by
  apply (mid_iff b hx p).mpr
  refine ⟨(mem_filter.mp a).1,fun h => (blocked_iff.mp a).2.2.1 ?_⟩
  rwa [h]

def Partners (r : X → Finset V) (w : X → ℝ) (g : V → V) :=
  ∀ x ∈ ground r, g x ∈ kept r x ∧ size w - 2*freq r w (g x) ≤
    ∑ i ∈ (middle r w ∩ blocked r x (g x)), w i

theorem choose_partners (b : Least r w) : ∃ g, Partners r w g := by
  have ex : ∀ x : V, ∃ z, x ∈ ground r → z ∈ kept r x ∧
      size w - 2*freq r w z ≤ ∑ i ∈ (middle r w ∩ blocked r x z), w i := by
    intro x
    by_cases hx : x ∈ ground r
    · obtain ⟨z,hz,h⟩ := blocked_bound b hx
      refine ⟨z,fun _ => ⟨hz,?_⟩⟩
      rw [inter_comm,← filter_mem_eq_inter]
      refine le_trans h (le_of_eq (sum_filter_of_ne ?_).symm)
      exact fun i hi e => (start_iff.mp
        (blocked_mid b.toFailure hx hz hi ((b.mass.pos i).lt_of_ne (Ne.symm e)))).1
    exact ⟨x,fun e => False.elim (hx e)⟩
  choose g e using ex
  exact ⟨g,e⟩

def available (r : X → Finset V) (g : V → V) (D : Finset V) (i : X) :=
  D.filter fun x => i ∈ blocked r x (g x)

theorem available_face (t : Table r) (g : V → V) (D : Finset V) (i : X) :
    Face r i (available r g D i) ∧
    Disjoint ((available r g D i).image g) (r i ∪ free r univ D i) := by
  have s : available r g D i ⊆ free r univ D i := fun _ h =>
    mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp (mem_filter.mp h).2).1⟩
  have l := face t univ D i
  refine ⟨⟨l.1.mono_left s,fun _ h => l.2 _ (h.trans s)⟩,disjoint_left.mpr ?_⟩
  intro z hz a
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨n,h⟩ := (mem_filter.mp (mem_filter.mp hx).2).2
  exact (mem_union.mp a).elim n (fun e => h (mem_filter.mp e).2)

theorem total_available (b : Least r w) (h : Partners r w g) (c : Ceiling r w d)
    (sub : D ⊆ ground r) (u : V → ℝ) (pos : ∀ x ∈ D, 0 ≤ u x)
    (ne : 0 < ∑ x ∈ D, u x) :
    (∑ x ∈ D, u x) * (∑ i ∈ middle r w, w i) <
      (d:ℝ) * ∑ i ∈ middle r w, (∑ x ∈ available r g D i, u x) * w i := by
  have a (x) (hx : x ∈ D) : u x * size w ≤
      ∑ i ∈ middle r w, (d:ℝ) * (if i ∈ blocked r x (g x) then u x else 0) * w i := by
    obtain ⟨hz,t⟩ := h x (sub hx)
    have k : size w ≤ (d:ℝ) * ∑ i ∈ (middle r w ∩ blocked r x (g x)), w i := by
      linarith only [c _ (mem_erase.mp hz).2,
        mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α := ℝ) d)]
    apply (mul_le_mul_of_nonneg_left k (pos x hx)).trans
    rw [← filter_mem_eq_inter,sum_filter,mul_sum,mul_sum]
    refine sum_le_sum fun i _ => ?_
    split <;> simp [mul_left_comm,mul_assoc]
  have l := (mul_lt_mul_of_pos_left (middle_loss b) ne)
  have z := sum_le_sum a
  rw [sum_comm] at z
  rw [← sum_mul] at z
  apply l.trans_le
  apply z.trans
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun i _ => by
    rw [← sum_mul,← mul_sum,← sum_filter,mul_assoc];rfl)

theorem simultaneous (b : Least r w) (h : Partners r w g) (c : Ceiling r w d)
    (sub : D ⊆ ground r) (u : V → ℝ) (pos : ∀ x ∈ D, 0 ≤ u x)
    (ne : 0 < ∑ x ∈ D, u x) :
    ∃ i ∈ middle r w, (∑ x ∈ D, u x) < (d:ℝ) * ∑ x ∈ available r g D i, u x := by
  have l := total_available b h c sub u pos ne
  rw [mul_sum,mul_sum] at l
  by_contra! no
  apply l.not_ge
  refine sum_le_sum fun i hi => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (no i hi) (b.mass.pos i)
end
end Frankl.Cube
