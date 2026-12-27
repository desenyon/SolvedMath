module
public import K.Pattern
@[expose] public section
noncomputable section
namespace Orbit
open Matrix Finset Equiv Complex
open scoped Kronecker ComplexOrder
variable {m : ℕ}

theorem gamma_sum (Q : Sq m) (Z : Sq 3) (w : Matrix (Fin 3) (Fin 3) ℝ)
    (hw : ∀ a b, Z a b = ↑(w a b)) :
    (Z ⊗ₖ Q).permanent.re = ∑ N ∈ patterns m, mono w N * (gamma Q N).re := by
  unfold permanent
  rw [re_sum,←sum_fiberwise_of_maps_to (fun σ _ => pattern_mem σ)]
  refine sum_congr rfl fun N _ => ?_
  rw [gamma,re_sum,mul_sum]
  refine sum_congr rfl fun σ h => ?_
  have e := (mem_filter.mp h).2
  rw [←e,mono_eval]
  simp only [kroneckerMap_apply,hw,prod_mul_distrib,←ofReal_prod,Complex.mul_re,
    ofReal_re,ofReal_im,zero_mul,sub_zero]

theorem beta_sum (m : ℕ) (w : Matrix (Fin 3) (Fin 3) ℝ) :
    w.permanent^m = ∑ N ∈ patterns m, mono w N * beta m N := by
  let f := fun (_ : Fin m) (s : Perm (Fin 3)) => ∏ i, w (s i) i
  have e : w.permanent^m = ∏ j, ∑ s, f j s := by simp [f,permanent]
  rw [e,Fintype.prod_sum,←sum_fiberwise_of_maps_to (fun s _ => pattern_mem (stacked s))]
  refine sum_congr rfl fun N _ => ?_
  rw [mul_comm,beta,←nsmul_eq_mul,←sum_const]
  refine sum_congr rfl fun s h => ?_
  rw [←(mem_filter.mp h).2,mono_eval,Fintype.prod_prod_type,prod_comm]
  rfl

theorem unfold_at_T (w : Matrix (Fin 3) (Fin 3) ℝ) (hw : ∀ a b, T a b = ↑(w a b)) :
    T.permanent = ↑w.permanent := by
  simp only [permanent,hw,ofReal_prod,ofReal_sum]
end Orbit
