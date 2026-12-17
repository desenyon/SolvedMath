import Interior

/-! A bound on the weight of each individual vertex, retaining the
extra contribution from all of its successors. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Expansion
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop} {T : Finset V} {q : V → ℤ}
  (h : Expansion r T q) (hr : IsOriented r) (ht : ¬HasTriangle r)
include h hr ht

theorem column_le (x : V) :
    ∑ u ∈ leftRows r T x, q u ≤ ∑ u ∈ absent r T x, q u := by
  have a := h.bound x (leftRows r T x) (fun _ k => (mem_left.mp k).1)
    (fun _ k => (mem_left.mp k).2)
  refine a.trans (sum_le_sum_of_subset_of_nonneg ?_ fun u hu _ =>
    (h.pos u (mem_absent.mp hu).1).le)
  intro v hv
  obtain ⟨hv,hn,u,hu,e⟩ := mem_entering.mp hv
  exact mem_absent.mpr ⟨hv,(two_steps hr ht e (mem_left.mp hu).2).resolve_left
    (fun he => hn (mem_left.mpr ⟨hv,he⟩))⟩

omit ht [Fintype V] in
theorem singleton_le {x y : V} (hx : x ∈ T) (e : r x y) :
    q x ≤ ∑ u ∈ leftRows r T x, q u := by
  have a := h.bound y {x} (singleton_subset_iff.mpr hx) (by simpa using e)
  have he : entering r T {x} = leftRows r T x := by
    ext v
    simp only [mem_entering,mem_singleton,exists_eq_left,mem_left]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,different hr h.2,h.2⟩⟩
  rwa [he,sum_singleton] at a

theorem budget {x y : V} (hx : x ∈ T) (e : r x y) :
    3*q x + ∑ u ∈ rightRows r T x, q u ≤ ∑ u ∈ T, q u := by
  classical
  have eq : q x + (∑ u ∈ leftRows r T x, q u) + (∑ u ∈ absent r T x, q u) +
      (∑ u ∈ rightRows r T x, q u) = ∑ u ∈ T, q u := by
    have d : q x = ∑ u ∈ T, if u = x then q u else 0 := by simp [hx]
    rw [d]
    unfold leftRows absent rightRows
    rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro u hu
    by_cases k : u = x
    · subst u
      simp [mem_neutral,hr.loopless]
    by_cases a : r u x
    · simp [k,mem_neutral,a,hr.asymmetric a]
    by_cases b : r x u <;> simp [k,Ne.symm k,mem_neutral,a,b]
  have := h.column_le hr ht x
  have := h.singleton_le hr hx e
  omega

theorem third {x : V} (hx : x ∈ T) (out : ∃ y ∈ T, r x y) :
    3*q x < ∑ u ∈ T, q u := by
  obtain ⟨y,hy,e⟩ := out
  have hp := sum_pos (f := q) (fun v hv => h.pos _ (mem_right.mp hv).1)
    (show (rightRows r T x).Nonempty from ⟨y,mem_right.mpr ⟨hy,e⟩⟩)
  exact (lt_add_of_pos_right _ hp).trans_le (h.budget hr ht hx e)

theorem total_margin : ∑ v ∈ T, q v * margin r v ≤ 0 := by
  have eh (v) : margin r v = ∑ x, entry r v x := by
    simp [entry,margin,sum_sub_distrib,total_mark,total_blank]
  simp_rw [eh,mul_sum]
  rw [sum_comm]
  apply sum_nonpos
  intro x _
  have := h.column_le hr ht x
  simp only [entry,mark,blank,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,
    ← sum_filter,sub_nonpos]
  exact this

end
end Triangle.Expansion
