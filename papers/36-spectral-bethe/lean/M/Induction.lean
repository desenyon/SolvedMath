module
public import M.Step
public import M.Coefficient
@[expose] public section
noncomputable section
namespace Bethe
open Matrix Finset Spectral
open scoped ComplexOrder
set_option maxHeartbeats 1400000
variable {I : Type*} [Fintype I] [DecidableEq I] {A : I → Sq I}

theorem normalized [Nonempty I] (ih : ∀ i : I, Bound (Gone i)) (s : ∀ i, State (A i)) :
    (disc A).re^2 ≤ ∏ i, F (A i) := by
  obtain ⟨B,p,h⟩ := maximize s
  exact (div_le_one (pos_prod s)).mp (h.trans ((div_le_one (pos_prod p.state)).mpr (p.step ih)))

theorem extend [Nonempty I] (ih : ∀ i : I, Bound (Gone i)) :
    Bound I := by
  intro A p
  refine ⟨positive ih p,?_⟩
  by_cases h : ∀ i, A i ≠ 0
  · choose s B hp hb e using fun i => normalize (p i) (h i)
    have ed : disc A = (↑(∏ i, s i) : ℂ)*disc B := by
      conv_lhs => rw [show A = fun i => (s i:ℂ) • B i from funext e]
      rw [disc_scale,Complex.ofReal_prod]
    have ef : ∏ i, F (A i) = (∏ i, s i)^2*(∏ i, F (B i)) := by
      rw [← prod_pow,← prod_mul_distrib]
      exact prod_congr rfl fun i _ => by rw [e i,F_scale _ (hp i)]
    rw [ed,ef,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_pow]
    exact mul_le_mul_of_nonneg_left (normalized ih hb) (sq_nonneg _)
  push Not at h
  obtain ⟨i,e⟩ := h
  rw [← slot_self A i,e,map_zero,Complex.zero_re,zero_pow (by decide : 2 ≠ 0)]
  exact prod_nonneg fun i _ => F_nonneg (p i)

theorem bound_all (I : Type*) [Fintype I] [DecidableEq I] : Bound I := by
  cases isEmpty_or_nonempty I with
  | inl h =>
    intro A _
    simp [disc,signC]
  | inr h =>
    apply extend
    intro i
    exact bound_all (Gone i)
termination_by Fintype.card I
decreasing_by
  exact Fintype.card_subtype_lt (p:=fun j => j ≠ i) (x:=i) (by simp)

theorem mixed_bound (p : ∀ i, (A i).PosSemidef) :
    ((mixed A).re : ℂ) = mixed A ∧ 0 ≤ (mixed A).re ∧ (mixed A).re^2 ≤ ∏ i, F (A i) := by
  rw [mixed_eq]
  exact ⟨disc_real p,bound_all I A p⟩
end Bethe
