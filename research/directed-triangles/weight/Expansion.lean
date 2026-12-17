import FiniteDual

/-! A weighted expansion inequality for every set with a common target.
The same integer weights work for every set and every target. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
open ArcDual
variable {V : Type*} [Fintype V] {r : V → V → Prop} {T D : Finset V}

open scoped Classical in
def entering (r : V → V → Prop) (T D : Finset V) :=
  T.filter fun v => v ∉ D ∧ ∃ u ∈ D, r v u

omit [Fintype V] in
@[simp] theorem mem_entering {v : V} :
    v ∈ entering r T D ↔ v ∈ T ∧ v ∉ D ∧ ∃ u ∈ D, r v u := by
  simp [entering]

structure Expansion (r : V → V → Prop) (T : Finset V) (q : V → ℤ) : Prop where
  pos : ∀ v ∈ T, 0 < q v
  bound : ∀ z, ∀ D ⊆ T, (∀ u ∈ D, r u z) →
    ∑ u ∈ D, q u ≤ ∑ u ∈ entering r T D, q u

open scoped Classical in
def cutScore (r : V → V → Prop) (D : Finset V) (v : V) : ℤ :=
  if v ∈ D then 1 else if ∃ u ∈ D, r v u then -1 else 0

theorem cut_attains {z : V} (hz : ∀ u ∈ D, r u z) : Attains r (cutScore r D) := by
  classical
  let b (v : V) : ℕ := if v ∈ D then 1 else 0
  let H (v : V) : ℕ := if v ∈ D ∨ ∃ u ∈ D, r v u then 1 else 0
  have hb (v : V) (h : 0 < b v) : r v z := by
    by_cases hv : v ∈ D
    · exact hz v hv
    simp [b,hv] at h
  have hs (v : V) : b v ≤ H v := by by_cases h : v ∈ D <;> simp [b,H,h]
  have hn (v u : V) (e : r v u) : b u ≤ H v := by
    by_cases hu : u ∈ D
    · have hh : ∃ u ∈ D, r v u := ⟨u,hu,e⟩
      simp [b,H,hh,hu]
    simp [b,hu]
  have he : cutScore r D = fun v => 2 * (b v : ℤ) - H v := by
    funext v
    by_cases k : v ∈ D
    · simp [cutScore,b,H,k]
    by_cases h : ∃ u ∈ D, r v u <;> simp [cutScore,b,H,k,h]
  rw [he]
  exact target r z b H hb hs hn

theorem Residual.expansion (h : Residual r T) : ∃ q, Expansion r T q := by
  classical
  let S := T.powerset.filter fun D => ∃ z, ∀ u ∈ D, r u z
  let F := S.image (cutScore r)
  have ha (f) (hf : f ∈ F) : Attains r f := by
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hf
    obtain ⟨z,hz⟩ := (mem_filter.mp hd).2
    exact cut_attains hz
  obtain ⟨q,hq,hf⟩ := h.finite_dual F ha
  refine ⟨q,hq,?_⟩
  intro z D hs hz
  have a := hf _ (mem_image.mpr ⟨D,mem_filter.mpr ⟨mem_powerset.mpr hs,z,hz⟩,rfl⟩)
  have b : dot T q (cutScore r D) = (∑ u ∈ D, q u) - ∑ u ∈ entering r T D, q u := by
    have he : D = T.filter (· ∈ D) := by ext v;simp;exact fun h => hs h
    unfold dot entering
    conv => rhs; lhs; arg 1; rw [he]
    rw [sum_filter,sum_filter,← sum_sub_distrib]
    apply sum_congr rfl
    intro v hv
    by_cases hd : v ∈ D
    · simp [cutScore,hd]
    by_cases k : ∃ u ∈ D, r v u <;> simp [cutScore,hd,k]
  exact sub_nonpos.mp (b ▸ a)

theorem simultaneous_expansion [Nonempty V] (hr : IsOriented r) :
    ∃ T : Finset V, T.Nonempty ∧ ∃ q, Expansion r T q := by
  obtain ⟨T,h⟩ := residual hr
  exact ⟨T,h.nonempty,h.expansion⟩

end
end Triangle
