module
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent

@[expose] public section
noncomputable section
namespace Modulus
variable {𝕜 : Type} [RCLike 𝕜]
open Equiv Finset RCLike
open scoped ComplexConjugate

variable {K D : Type}

def splice (p : K → Bool) (x y : K → D) : K → D := fun i => if p i then y i else x i

def shuffle (p : K → Bool) : Perm ((K → D) × (K → D)) :=
  let f := fun z : (K → D) × (K → D) => (splice p z.1 z.2,splice p z.2 z.1)
  have h : Function.Involutive f := by
    intro z
    ext i <;> cases e : p i <;> simp [f,splice,e]
  ⟨f,f,h,h⟩

variable [Fintype K] [DecidableEq K] [Fintype D]

theorem splice_sum (p : K → Bool) (H : (K → D) → 𝕜) :
    (∑ x, ∑ y, H (splice p x y)) = (Fintype.card (K → D) : 𝕜) * ∑ x, H x := by
  have h := Equiv.sum_comp (shuffle p) (fun z : (K → D) × (K → D) => H z.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simp only [sum_const,card_univ,nsmul_eq_mul,←mul_sum] at h
  exact h

variable [Nonempty D]

theorem reflect_sum (p q : K → Bool) (τ : Perm K) (H : (K → D) → 𝕜)
    (h : ∀ x y : K → D, H (splice p x y) = H x)
    (g : ∀ x y : K → D, H (splice p x y ∘ τ) = H (splice q x (y ∘ τ))) :
    0 ≤ re (∑ x, H x * conj (H (x ∘ τ))) := by
  let C := (Fintype.card (K → D) : 𝕜)
  let E := fun x => ∑ y, H (splice q x y)
  have e (x y) : E (splice q x y) = E x := by
    apply sum_congr rfl
    intro z _
    have eq : splice q (splice q x y) z = splice q x z := by
      funext i; cases w : q i <;> simp [splice,w]
    rw [eq]
  have h1 : C * (∑ x, H x * conj (H (x ∘ τ))) = ∑ x, H x * conj (E x) := by
    rw [←splice_sum p (fun x => H x * conj (H (x ∘ τ)))]
    apply sum_congr rfl
    intro x _
    simp only [g,h,E,map_sum,mul_sum]
    apply Fintype.sum_equiv (arrowCongr τ.symm (Equiv.refl D))
    intro y; rfl
  have h2 : C * (∑ x, H x * conj (E x)) = ∑ x, E x * conj (E x) := by
    rw [←splice_sum q (fun x => H x * conj (E x))]
    apply sum_congr rfl
    intro x _
    simp only [e,←sum_mul]
    rfl
  have hc : 0 < (Fintype.card (K → D):ℝ) := by exact_mod_cast Fintype.card_pos
  have he : 0 ≤ re (C * (C * (∑ x, H x * conj (H (x ∘ τ))))) := by
    rw [h1,h2,map_sum]
    apply sum_nonneg
    intro x _
    rw [mul_conj,← ofReal_pow,ofReal_re]
    exact sq_nonneg _
  simp only [C,mul_re,natCast_re,natCast_im,zero_mul,sub_zero] at he
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right he hc) hc

end Modulus
