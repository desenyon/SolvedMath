module
public import M.Scale

@[expose] public section
noncomputable section
namespace Bases
open Modulus Finset Real Equiv Matrix
open scoped ComplexOrder
variable {K H T : Type} [Fintype K] [DecidableEq K] [Fintype H] [Fintype T]
variable {p : ℕ} {A : Matrix K K ℂ} {c : H → Perm K} {B : T → Finset K} {w : T → ℝ}
  {α : ℝ}

def envelope (A : Matrix K K ℂ) (α : ℝ) :=
  diagMass A ^ (1-2*α) * A.permanent.re ^ (2*α)

theorem permanent_real (ha : A.PosSemidef) : A.permanent.im = 0 ∧ 0 ≤ A.permanent.re := by
  obtain ⟨V,rfl⟩ := factor_psd ha
  exact gram_real V

theorem packed_bound (hp : Good p) (hα : 0 ≤ α) (hn : (p:ℝ)*α ≤ 1)
    (h : Packing (fun g i => c g i) B w α) (ha : A.PosSemidef) :
    absSum A c ≤ envelope A α ∧ envelope A α ≤ A.permanent.re := by
  obtain ⟨V,rfl⟩ := factor_psd ha
  have hβ : 2*α < 1 := by
    have : (8:ℝ) ≤ p := by exact_mod_cast hp.1
    nlinarith
  unfold envelope
  by_cases hd : ∀ i, 0 < (gram V i i).re
  · obtain ⟨U,hu,hp',ha'⟩ := scale_to_unit hd c
    have hD : 0 < diagMass (gram V) := prod_pos fun i _ => hd i
    have hU := unit_lower hp hu
    rw [ha',hp',Real.mul_rpow hD.le (zero_le_one.trans hU),←mul_assoc,
      ←Real.rpow_add hD,sub_add_cancel,Real.rpow_one]
    refine ⟨mul_le_mul_of_nonneg_left (unit_bound hp hα hn h hu) hD.le,?_⟩
    apply mul_le_mul_of_nonneg_left _ hD.le
    exact (Real.rpow_le_rpow_of_exponent_le hU hβ.le).trans_eq (Real.rpow_one _)
  obtain ⟨i,hi⟩ := not_forall.mp hd
  have hz := zero_column hi
  have hD : diagMass (gram V) = 0 :=
    prod_eq_zero (mem_univ i) (by rw [hz i,Complex.zero_re])
  have hZ : absSum (gram V) c = 0 :=
    sum_eq_zero fun g _ => prod_eq_zero (mem_univ i) (by rw [hz,norm_zero])
  rw [hD,hZ,permanent_zero_col i hz,Real.zero_rpow (sub_pos.mpr hβ).ne',zero_mul,
    Complex.zero_re]
  exact ⟨le_rfl,le_rfl⟩
end Bases
