module
public import M.Partition

@[expose] public section
noncomputable section
namespace Modulus
variable {𝕜 : Type} [RCLike 𝕜]
open Equiv Finset RCLike
open scoped ComplexConjugate

variable {K D H : Type} [Fintype K] [DecidableEq K] [Fintype D] [Fintype H]

def project (e : H → Perm K) (F : (K → D) → 𝕜) (x : K → D) := ∑ h, F (x ∘ e h)

def pairingSum (F G : (K → D) → 𝕜) := ∑ x, conj (F x)*G x

def symmSum (F : (K → D) → 𝕜) := pairingSum F (project id F)

theorem symmSum_expand (F : (K → D) → 𝕜) :
    symmSum F = ∑ σ : Perm K, ∑ x, conj (F x)*F (x ∘ σ) := by
  unfold symmSum pairingSum project
  simp only [mul_sum,id_eq]; rw [sum_comm]

omit [Fintype D] in
theorem full_invariant (F : (K → D) → 𝕜) (σ : Perm K) (x : K → D) :
    project id F (x ∘ σ) = project id F x :=
  Equiv.sum_comp (Equiv.mulLeft σ) (fun τ : Perm K => F (x ∘ τ))

omit [Fintype D] in
theorem project_twice (e : H → Perm K) (F : (K → D) → 𝕜) (x : K → D) :
    project id (project e F) x = Fintype.card H * project id F x := by
  unfold project
  rw [sum_comm]
  have he (h : H) : (∑ σ : Perm K, F ((x ∘ σ) ∘ e h)) =
      ∑ σ : Perm K, F (x ∘ σ) :=
    Equiv.sum_comp (Equiv.mulRight (e h)) (fun τ : Perm K => F (x ∘ τ))
  simp only [id_eq]
  rw [sum_congr rfl (fun h _ => he h),sum_const,card_univ,nsmul_eq_mul]

theorem pull (e : H → Perm K) (F G : (K → D) → 𝕜)
    (h : ∀ t x, G (x ∘ e t) = G x) :
    pairingSum (project e F) G = Fintype.card H * pairingSum F G := by
  have he (t : H) : ∑ x, conj (F (x ∘ e t))*G x = pairingSum F G := by
    apply Fintype.sum_equiv (arrowCongr (e t).symm (Equiv.refl D))
    intro x
    change _ = conj (F (x ∘ e t))*G (x ∘ e t)
    rw [h]
  simp only [pairingSum,project,map_sum,sum_mul]
  rw [sum_comm]
  simp only [he,sum_const,card_univ,nsmul_eq_mul,pairingSum]

theorem full_scale (e : H → Perm K) (F : (K → D) → 𝕜) :
    symmSum (project e F) = Fintype.card H * (Fintype.card H * symmSum F) := by
  have h := pull e F (project id F) (fun t x => full_invariant F (e t) x)
  unfold symmSum
  rw [←h]
  simp only [pairingSum,project_twice,mul_left_comm (conj _ ) (Fintype.card H:𝕜),mul_sum]

end Modulus
