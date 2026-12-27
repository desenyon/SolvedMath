module
public import M.Sharp

@[expose] public section
noncomputable section
namespace Bethe
open Matrix Real Spectral
open scoped ComplexOrder

variable {I : Type*} [Fintype I] [DecidableEq I] {A : I → Sq I}

/-- Mixed discriminants in coefficient normalization. Every input is positive
semidefinite with trace one. There is no condition on the sum of the inputs. -/
theorem mixed_discriminant_upper (s : ∀ i, State (A i)) :
    ((mixed A).re:ℂ) = mixed A ∧ 0 ≤ (mixed A).re ∧
    (mixed A).re ≤ ∏ i, rowFactor (spectrum (s i).1) ∧
    ∏ i, rowFactor (spectrum (s i).1) ≤
      (√2)^Fintype.card I * ∏ i, ∏ j, (1-spectrum (s i).1 j)^(1-spectrum (s i).1 j) := by
  obtain ⟨e,p,_⟩ := mixed_bound (fun i => (s i).1)
  exact ⟨e,p,spectral_bound s⟩

omit [DecidableEq I] in
/-- The spectral factor for one trace-one input and its equality condition. -/
theorem sharp_row {a : I → ℝ} (p : ∀ i, 0 ≤ a i) (s : ∑ i, a i = 1) :
    rowFactor a ≤ √2 * factor a ∧ (rowFactor a = √2 * factor a ↔
      ∃ i j, i ≠ j ∧ a i = 1/2 ∧ a j = 1/2 ∧ ∀ k, k ≠ i → k ≠ j → a k = 0) :=
  row_sharp ⟨p,s⟩

/-- Equality examples in every even dimension. -/
theorem even_equality (I : Type*) [Fintype I] [DecidableEq I] :
    ∃ (A : I × Bool → Sq (I × Bool)) (s : ∀ i, State (A i)),
      (mixed A).re = (√2)^Fintype.card (I × Bool) * ∏ i, factor (spectrum (s i).1) :=
  ⟨_,blocks_state,even_sharp I⟩

/-- Infimum over simultaneous determinant-one congruences of products of
spectral Bethe factors. No normalization of the inputs is needed. -/
theorem variational_upper (p : ∀ i, (A i).PosSemidef) :
    (mixed A).re ≤ (√2)^Fintype.card I * capacity p :=
  capacity_bound p

/-- Both bases are necessary already on two copies of the half identity. -/
theorem sharp_base {C : ℝ} (hC : 0 ≤ C)
    (h : (mixed twin).re ≤ C^2*capacity (fun i => (twin_state i).1) ∨
      (mixed twin).re ≤ C^2*∏ i, factor (spectrum (twin_state i).1)) :
    √2 ≤ C := by
  have e (i : Bool) : factor (spectrum (twin_state i).1) = 1/2 := by
    rw [twin_spec i rfl]
    exact half_factor (a:=fun _ : Bool => 1/2)
      ⟨fun _ => by norm_num,by norm_num [Fintype.sum_bool]⟩ (fun _ => .inr rfl)
  rw [twin_disc,twin_capacity,Fintype.prod_bool,e,e] at h
  exact sqrt_le_iff.mpr ⟨hC,by rcases h with h|h <;> linarith⟩
end Bethe
