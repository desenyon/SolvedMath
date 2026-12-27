module
public import M.Letters
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
namespace Remainder
open Finset Equiv Modulus
open scoped ComplexConjugate

variable {I J : Type} [Fintype I]
def size (F : I → ℂ) : ℝ := ‖(WithLp.toLp 2 F : EuclideanSpace ℂ I)‖

theorem size_nn (F : I → ℂ) : 0 ≤ size F := norm_nonneg _

theorem size_sq (F : I → ℂ) : size F ^ 2 = ∑ i, ‖F i‖^2 :=
  EuclideanSpace.norm_sq_eq _

theorem size_add (F G : I → ℂ) : size (F + G) ≤ size F + size G := by
  unfold size
  rw [WithLp.toLp_add]
  exact norm_add_le _ _

theorem size_sub (F G : I → ℂ) : size (F - G) ≤ size F + size G := by
  unfold size
  rw [WithLp.toLp_sub]
  exact norm_sub_le _ _

theorem size_smul (a : ℂ) (F : I → ℂ) : size (a • F) = ‖a‖ * size F := by
  unfold size
  rw [WithLp.toLp_smul,norm_smul]

theorem size_sum (e : Finset J) (f : J → I → ℂ) :
    size (∑ j ∈ e, f j) ≤ ∑ j ∈ e, size (f j) := by
  unfold size
  rw [WithLp.toLp_sum]
  exact norm_sum_le _ _

variable {K B : Type} [Fintype K] [DecidableEq K] [Fintype B]

theorem full_sq (F : (K → B) → ℂ) :
    size (project id F)^2 = fac (Fintype.card K) * (symmSum F).re := by
  have h := congrArg Complex.re (full_norm F)
  rw [size_sq]
  simp only [Fintype.card_perm,Complex.mul_re,Complex.natCast_im,Complex.natCast_re,
    zero_mul,sub_zero,Complex.ofReal_re,Complex.normSq_eq_norm_sq] at h
  exact h.symm

def atom (x y : K → D) : ℂ := if y=x then 1 else 0

theorem kernel_sq (x : K → D) :
    size (project id (atom x)) ^ 2 =
      fac (Fintype.card K) * ratio (Fintype.card K) (count x 1) (count x 2) := by
  rw [full_sq,symmSum,pairingSum]
  have a : ∑ y, conj (atom x y) * project id (atom x) y = project id (atom x) x := by
    rw [sum_eq_single x]
    · simp [atom]
    · intro b _ hb
      simp [atom,hb]
    · simp
  rw [a]
  have u : project id (atom x) x = (Fintype.card {σ : Perm K // x = x ∘ σ}:ℂ) := by
    change ∑ σ : Perm K, atom x (x ∘ σ) = _
    rw [←sum_matches, sum_eq_single x]
    · simp [atom]
    · intro b _ hb
      simp [atom,hb]
    · simp
  rw [u,match_card]
  simp only [↓reduceIte,←count_card,Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  change _ * (↑(count x 0).factorial *
    ((↑(count x 1).factorial:ℂ) * ↑(count x 2).factorial)).re = _
  unfold ratio
  rw [show Fintype.card K-(count x 1+count x 2) = count x 0 by
    have := count_total x; omega]
  simp only [Complex.mul_re,Complex.natCast_im,Complex.natCast_re,zero_mul,sub_zero,fac,mul_assoc]

theorem kernel_bound (F : (K → D) → ℂ) :
    size (project id F) ≤ ∑ x, ‖F x‖ * size (project id (atom x)) := by
  have e : project id F = ∑ x, F x • project id (atom x) := by
    funext y
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,project,id_eq,mul_sum]
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun x (σ : Perm K) => F x * atom x (y ∘ σ))]
    apply sum_congr rfl
    intro σ _
    simp [atom,mul_ite]
  rw [e]
  exact (size_sum _ _).trans (by simp only [size_smul,le_refl])

end Remainder
