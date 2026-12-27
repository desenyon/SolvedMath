module
public import R.Example
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section
noncomputable section
namespace Plane
open Filter Topology Matrix Real

def scores (P : ℕ → Prop) : Set ℝ :=
  {x | ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
    (A : Matrix (Option I) (Option I) ℝ),
    1 ≤ Fintype.card I ∧ A.PosSemidef ∧ (∀ i, 0 < A i i) ∧ P A.rank ∧
      x = selected A / A.permanent}

def rates (r : ℕ) := selected (exampleA r) / (exampleA r).permanent

theorem ratio_formula (r : ℕ) :
    rates r = (2*sharp+2*sharp^2) / (1+6*sharp^2+1/((r:ℝ)+1)) := by
  have hp := fp r
  have e : (exampleA r).permanent =
      (1+6*sharp^2+1/((r:ℝ)+1))*(fac r*((r:ℝ)+1)^2) := by
    rw [example_per,fac_succ (r+1),fac_succ r,level_sq]
    push_cast
    field_simp
    ring
  have b : selected (exampleA r) =
      (2*sharp+2*sharp^2)*(fac r*((r:ℝ)+1)^2) := by
    rw [example_sel,fac_succ,level_sq]
    ring
  rw [rates,b,e,mul_div_mul_right _ _ (by positivity)]

theorem limiting : Tendsto rates atTop (𝓝 sharp) := by
  have a : 0 < 1+6*sharp^2 := by positivity
  have e : (2*sharp+2*sharp^2)/(1+6*sharp^2+0) = sharp := by
    rw [add_zero,div_eq_iff a.ne']
    linear_combination -sharp * sharp_sq
  have h : Tendsto rates atTop (𝓝 ((2*sharp+2*sharp^2)/(1+6*sharp^2+0))) := by
    rw [show rates = (fun r : ℕ => (2*sharp+2*sharp^2)/(1+6*sharp^2+1/((r:ℝ)+1))) from by funext r; exact ratio_formula r]
    exact tendsto_const_nhds.div (tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))) (by linarith)
  rw [e] at h
  exact h

theorem in_scores (P : ℕ → Prop) (h : P 2) (r : ℕ) : rates r ∈ scores P :=
  ⟨Idx r,inferInstance,inferInstance,exampleA r,by rw [size_idx]; omega,example_psd r,
    example_diag r,(example_rank r).symm ▸ h,rfl⟩

theorem optimal (P : ℕ → Prop) (h : P 2) (hp : ∀ k, P k → k ≤ 2) :
    IsLUB (scores P) sharp := by
  constructor
  · rintro _ ⟨I,f,d,A,_,ha,hq,hr,rfl⟩
    exact (matrix_bound ha hq (hp _ hr)).2
  · intro y hy
    exact le_of_tendsto' limiting (fun r => hy (in_scores P h r))

theorem at_most_two : IsLUB (scores (fun k => k ≤ 2)) ((1+√7)/6) :=
  optimal _ le_rfl (fun _ h => h)

theorem exactly_two : IsLUB (scores (fun k => k = 2)) ((1+√7)/6) :=
  optimal _ rfl (fun _ h => h.le)

theorem sharp_constant : sSup (scores (fun k => k ≤ 2)) = (1+√7)/6 :=
  at_most_two.csSup_eq ⟨_,in_scores (fun k => k ≤ 2) le_rfl 0⟩
end Plane
