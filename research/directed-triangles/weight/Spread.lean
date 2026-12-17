import Third

/-! Spread of the difference between first and exact second
neighborhood sizes. The support is strictly too large in total
weight for three vertices to account for all of it. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V : Type*} [Fintype V] {r : V → V → Prop}
  {T : Finset V} {q : V → ℤ} {c : ℤ}

def spreadCost (r : V → V → Prop) (c : ℤ) (v : V) : ℤ :=
  max 0 (c - margin r v)

section
variable [DecidableEq V]

def excess (r : V → V → Prop) (v : V) : ℤ :=
  (secondNeighbors r v).card - ((firstNeighbors r v).card : ℤ)

theorem Expansion.total_excess (h : Expansion r T q) (hr : IsOriented r) :
    0 ≤ ∑ v ∈ T, q v * excess r v := by
  classical
  have eq (v : V) : excess r v = ∑ x, (bit (secondNeighbors r v) x - mark r v x) := by
    simp [excess,sum_sub_distrib,total,total_mark]
  simp_rw [eq,mul_sum]
  rw [sum_comm]
  apply sum_nonneg
  intro x _
  simp only [bit,mark,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,
    ← sum_filter,sub_nonneg]
  have a := h.bound x (leftRows r T x) (fun _ k => (mem_left.mp k).1)
    (fun _ k => (mem_left.mp k).2)
  refine a.trans (sum_le_sum_of_subset_of_nonneg ?_ fun u hu _ =>
    (h.pos u (mem_filter.mp hu).1).le)
  intro v hv
  obtain ⟨hv,hn,u,hu,e⟩ := mem_entering.mp hv
  have f := (mem_left.mp hu).2
  exact mem_filter.mpr ⟨hv,mem_secondNeighbors.mpr ⟨(apart hr e f).symm,
    fun he => hn (mem_left.mpr ⟨hv,he⟩),u,e,f⟩⟩

theorem spread_exact [Nonempty V] (hr : IsOriented r) (ht : ¬HasTriangle r)
    (ho : ∀ v, 0 < (firstNeighbors r v).card) (hc : 0 < c) :
    3*c < ∑ v, max 0 (c + excess r v) := by
  obtain ⟨T,hn,hout,q,h⟩ := internal_expansion hr (fun v => by
    obtain ⟨z,hz⟩ := card_pos.mp (ho v)
    exact ⟨z,mem_firstNeighbors.mp hz⟩)
  obtain ⟨x,hx,hm⟩ := exists_max_image T q hn
  let f := fun v => max 0 (c + excess r v)
  have he : c * (∑ u ∈ T, q u) ≤ ∑ u ∈ T, q x * f u := by
    calc
      _ ≤ c * (∑ u ∈ T, q u) + ∑ u ∈ T, q u * excess r u :=
        le_add_of_nonneg_right (h.total_excess hr)
      _ = ∑ u ∈ T, q u * (c + excess r u) := by
        rw [mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun u _ => by ring
      _ ≤ _ := by
        apply sum_le_sum
        intro u hu
        exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (h.pos u hu).le).trans
          (mul_le_mul_of_nonneg_right (hm u hu) (le_max_left _ _))
  have hh : ∑ u ∈ T, f u ≤ ∑ u, f u :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => le_max_left _ _
  rw [← mul_sum] at he
  apply lt_of_mul_lt_mul_left _ (h.pos x hx).le
  calc
    _ = c * (3*q x) := by ring
    _ < c * ∑ u ∈ T, q u := mul_lt_mul_of_pos_left (h.third hr ht hx (hout x hx)) hc
    _ ≤ _ := he.trans (mul_le_mul_of_nonneg_left hh (h.pos x hx).le)
end

theorem spread [Nonempty V] (hr : IsOriented r) (ht : ¬HasTriangle r)
    (ho : ∀ v, 0 < (firstNeighbors r v).card) (hc : 0 < c) :
    3*c < ∑ v, spreadCost r c v := by
  classical
  refine (spread_exact hr ht ho hc).trans_le (sum_le_sum fun v _ => ?_)
  unfold excess spreadCost margin
  have := second_bound hr ht v
  omega

end
end Triangle
