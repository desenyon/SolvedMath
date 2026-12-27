module
public import M.Kernel

@[expose] public section
noncomputable section
namespace Remainder
open Finset Equiv Modulus Matrix
open scoped ComplexConjugate
variable {K B : Type} [Fintype K] [DecidableEq K] [Fintype B]

def term {R : Type} [CommMonoid R] (A : Matrix K K R) (σ : Perm K) := ∏ i, A (σ i) i

def weight (t : K → ℂ) (σ : Perm K) := ∑ i, conj (t (σ i)) * t i

def quad (A : Matrix K K ℂ) (t : K → ℂ) := ∑ σ : Perm K, term A σ * weight t σ

def flag (V : K → B → ℂ) (t : K → ℂ) (σ : Perm K) (p : K × (K → B)) :=
  t (σ.symm p.1) * word V (p.2 ∘ σ)

def mark (V : K → B → ℂ) (t : K → ℂ) (p : K × (K → B)) :=
  ∑ σ : Perm K, flag V t σ p

theorem gram_term (V : K → B → ℂ) (σ : Perm K) :
    term (gram V) σ = ∑ x, conj (word V x) * word V (x ∘ σ) := by
  simp only [term,gram_apply]
  rw [Fintype.prod_sum (κ:=fun _ => B)]
  symm
  apply Fintype.sum_equiv (arrowCongr σ.symm (Equiv.refl B))
  intro x
  change conj (word V x)*word V (x ∘ σ) =
    ∏ i, conj (V (σ i) (x (σ i)))*V i (x (σ i))
  rw [prod_mul_distrib,Equiv.prod_comp σ (fun i => conj (V i (x i)))]
  rw [word,map_prod]
  rfl

theorem two_flags (V : K → B → ℂ) (t : K → ℂ) (σ τ : Perm K) :
    (∑ p, conj (flag V t σ p) * flag V t (σ * τ) p) =
      term (gram V) τ * weight t τ := by
  rw [gram_term,weight,mul_comm,sum_mul]
  simp only [mul_sum]
  rw [←Fintype.sum_prod_type (fun q : K × (K → B) =>
    (conj (t (τ q.1)) * t q.1) * (conj (word V q.2) * word V (q.2 ∘ τ)))]
  symm
  apply Fintype.sum_equiv (prodCongr (σ * τ) (arrowCongr σ (Equiv.refl B)))
  rintro ⟨i,x⟩
  change _ = conj (t (σ.symm (σ (τ i))) * word V ((x ∘ σ.symm) ∘ σ)) *
    (t ((σ*τ).symm ((σ*τ) i)) * word V ((x ∘ σ.symm) ∘ (σ*τ)))
  have h : (x ∘ σ.symm) ∘ σ = x := by funext i; simp
  have g : (x ∘ σ.symm) ∘ (σ*τ) = x ∘ τ := by funext i; simp
  rw [h,g,symm_apply_apply,symm_apply_apply,map_mul]
  dsimp
  ring

theorem mark_gram (V : K → B → ℂ) (t : K → ℂ) :
    (size (mark V t)^2:ℝ) = fac (Fintype.card K) * (quad (gram V) t).re := by
  have e : (↑(size (mark V t)^2):ℂ) =
      (Fintype.card (Perm K):ℂ) * quad (gram V) t := by
    rw [size_sq,Complex.ofReal_sum]
    simp only [Complex.sq_norm,←Complex.mul_conj,mark,map_sum,sum_mul,mul_sum]
    rw [sum_comm]
    rw [←nsmul_eq_mul,←card_univ,←sum_const]
    apply sum_congr rfl
    intro σ _
    rw [sum_comm,quad]
    symm
    apply Fintype.sum_equiv (Equiv.mulLeft σ)
    intro τ
    rw [←two_flags V t σ τ]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have u := congrArg Complex.re e
  simpa only [Complex.ofReal_re, Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero,Fintype.card_perm,fac] using u

end Remainder
