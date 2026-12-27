module
public import S.Simplex
public import S.Laguerre

@[expose] public section
noncomputable section
namespace Four
open Matrix Finset Real MeasureTheory Set
open scoped Kronecker

theorem term_fac (k : ℕ) (j : Fin (k+1)) :
    fac (k-j.val)*mag k 1 j*mag k (-1/4) j = fac k * scaledTerm k j := by
  rw [scaledTerm,mag,one_pow,one_mul,←bin_fac (show j.val ≤ k by omega)]
  have := fp j.val
  field_simp

theorem full_fac (k : ℕ) (z : Copies k) :
    weight (idxs k z) * mags k 1 z * mags k (-1/4) z =
      fac k^4 * (amplitude k z * fac (tot k z)) := by
  have he := congrArg (fun f : Fin 4 → ℝ => ∏ i, f i)
    (funext (fun i => term_fac k (z i)))
  simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at he
  rw [idxs_weight,mags,mags,amplitude]
  linear_combination fac (tot k z)*he

theorem laguerre_identity (k : ℕ) :
    pate k = (4/3:ℝ)^(4*k) * ∫ x in Ioi (0:ℝ), exp (-x)*laguerre k (x/4)^4 := by
  have hh := paired_diag (family k (-1/4)) (family k 1) univ (idxs k)
    (mags k 1) (lf_all k 1) (mags k (-1/4)) (lf_all k (-1/4)) (idxs_inj k).injOn
  simp only [paired_simplex,permanent_smul,Fintype.card_prod,Fintype.card_fin,
    full_fac,←mul_sum] at hh
  rw [pate,transpose_factors,(lag_expanded k).2]
  change _ / fac k ^ 4 = _
  have := fp k
  rw [div_eq_iff (by positivity),mul_right_comm,mul_assoc]
  rw [←hh,←mul_assoc,←mul_pow]
  norm_num

/-- Both formulations of the tetrahedral moment problem, with the same probability measure. -/
theorem simplex_stieltjes :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Icc 0 (256/81:ℝ))ᶜ = 0 ∧
      ∀ k : ℕ, Integrable (fun x : ℝ => x^k) μ ∧
        IntegrableOn (fun x => exp (-x)*laguerre k (x/4)^4) (Ioi (0:ℝ)) ∧
        (ones k ⊗ₖ simplex).permanent / (k.factorial : ℝ)^4 = (∫ x, x^k ∂μ) ∧
        (4/3:ℝ)^(4*k) * (∫ x in Ioi (0:ℝ), exp (-x)*laguerre k (x/4)^4) = ∫ x, x^k ∂μ := by
  obtain ⟨μ,hp,hs,h⟩ := simplex_four
  rw [show (256/81:ℝ) = (4/3:ℝ)^4 by norm_num]
  exact ⟨μ,hp,hs,fun k => ⟨(h k).1,(lag_expanded k).1,(h k).2,
    (laguerre_identity k).symm.trans (h k).2⟩⟩

end Four
