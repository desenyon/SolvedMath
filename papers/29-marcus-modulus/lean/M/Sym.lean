module
public import M.Partition

@[expose] public section
noncomputable section
namespace Modulus
open Equiv Finset Complex
open scoped ComplexConjugate

variable {K D H : Type} [Fintype K] [DecidableEq K] [Fintype D] [Fintype H]

def project (e : H → Perm K) (F : (K → D) → ℂ) (x : K → D) := ∑ h, F (x ∘ e h)

def pairingSum (F G : (K → D) → ℂ) := ∑ x, conj (F x)*G x

def symmSum (F : (K → D) → ℂ) := pairingSum F (project id F)

theorem symmSum_expand (F : (K → D) → ℂ) :
    symmSum F = ∑ σ : Perm K, ∑ x, conj (F x)*F (x ∘ σ) := by
  unfold symmSum pairingSum project
  simp only [mul_sum,id_eq]; rw [sum_comm]

omit [Fintype D] in
theorem full_invariant (F : (K → D) → ℂ) (σ : Perm K) (x : K → D) :
    project id F (x ∘ σ) = project id F x :=
  Equiv.sum_comp (Equiv.mulLeft σ) (fun τ : Perm K => F (x ∘ τ))

omit [Fintype D] in
theorem project_twice (e : H → Perm K) (F : (K → D) → ℂ) (x : K → D) :
    project id (project e F) x = Fintype.card H * project id F x := by
  unfold project
  rw [sum_comm]
  have he (h : H) : (∑ σ : Perm K, F ((x ∘ σ) ∘ e h)) =
      ∑ σ : Perm K, F (x ∘ σ) :=
    Equiv.sum_comp (Equiv.mulRight (e h)) (fun τ : Perm K => F (x ∘ τ))
  simp only [id_eq]
  rw [sum_congr rfl (fun h _ => he h),sum_const,card_univ,nsmul_eq_mul]

theorem pull (e : H → Perm K) (F G : (K → D) → ℂ)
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

theorem full_scale (e : H → Perm K) (F : (K → D) → ℂ) :
    symmSum (project e F) = Fintype.card H * (Fintype.card H * symmSum F) := by
  have h := pull e F (project id F) (fun t x => full_invariant F (e t) x)
  unfold symmSum
  rw [←h]
  simp only [pairingSum,project_twice,mul_left_comm (conj _ ) (Fintype.card H:ℂ),mul_sum]

theorem restricted [Nonempty H] (e : H → Perm K) (he : Function.Injective e)
    (F : (K → D) → ℂ)
    (inv : ∀ t x, project e F (x ∘ e t) = project e F x)
    (hn : ∀ σ : Perm K, 0 ≤ (∑ x, conj (project e F x)*project e F (x ∘ σ)).re) :
    (pairingSum F (project e F)).re ≤ (symmSum F).re := by
  let Q := fun σ : Perm K => ∑ x, conj (project e F x)*project e F (x ∘ σ)
  have h : (∑ t, Q (e t)).re ≤ (symmSum (project e F)).re := by
    rw [symmSum_expand,re_sum,re_sum]
    have him := sum_le_univ_sum_of_nonneg (s:=univ.image e) (f:=fun σ => (Q σ).re) hn
    rw [sum_image he.injOn] at him
    exact him
  have hq (t : H) : Q (e t) = pairingSum (project e F) (project e F) := by
    simp only [Q,inv,pairingSum]
  simp only [hq,sum_const,card_univ,nsmul_eq_mul,full_scale,pull e F _ inv,
    mul_re,natCast_re,natCast_im,zero_mul,sub_zero] at h
  have hp : (0:ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left h hp) hp

end Modulus
