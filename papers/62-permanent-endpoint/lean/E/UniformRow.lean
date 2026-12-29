module
public import E.Upper

@[expose] public section
noncomputable section
namespace Expo
open Real Filter Finset
open scoped Classical Topology
variable {F I : Type} [Field F] [Fintype F] [Fintype I] [DecidableEq I]

theorem flat_zero (χ : CharF F) (h : χ ≠ 0) : coef (flat F) χ = 0 := by
  simp only [coef,flat,← mul_sum,AddChar.sum_eq_zero_iff_ne_zero.mpr h,mul_zero]

theorem nonnegative_probe (v : I → F) (χ : CharF F) :
    0 ≤ probe (fun _ => flat F) v 0 χ := by
  by_cases e : ∀ i, pull χ (v i) = (0 : CharF F)
  · simp only [probe,sub_zero,lin_char,e,AddChar.zero_apply,prod_const_one,Complex.one_re,avg_const]
    exact zero_le_one
  push Not at e
  obtain ⟨i,g⟩ := e
  have q := probe_norm (fun _ => flat F) v 0 χ
  rw [prod_eq_zero (mem_univ i) (by rw [flat_zero _ g,norm_zero])] at q
  exact (abs_nonpos_iff.mp q).ge

theorem uniform_floor (v : I → F) :
    1/size F ≤ pr (joint (fun _ => flat F)) (fun x => lin v x = 0) := by
  have u := single_le_sum (s:=univ) (f:=probe (fun _ => flat F) v 0)
    (fun χ _ => nonnegative_probe v χ) (mem_univ 0)
  rw [probe_zero,probe_sum] at u
  rw [div_le_iff₀ (size_pos F),mul_comm]
  exact u
