module
public import M.Orbit

@[expose] public section
noncomputable section
namespace Modulus
open Equiv Finset Matrix RCLike Sum
open scoped ComplexConjugate
variable {𝕜 : Type} [RCLike 𝕜] {I J : Type} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {r : ℕ}

def terms (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] : ℝ :=
  (Fintype.card (Perm (I ⊕ J)) : ℝ) + Fintype.card (Perm I × Perm J)

def changeGap (F : (I ⊕ J → Bool) → 𝕜) (x : I ⊕ J → Bool) :=
  conj (F x) * (project id F x - project blocks F x)

theorem gap_expand (V : I ⊕ J → Bool → 𝕜) :
    gap (gram V) = ∑ x, re (changeGap (word V) x) := by
  have he : pairingSum (word V) (project blocks (word V)) =
      symmSum (word (V ∘ inl)) * symmSum (word (V ∘ inr)) := by
    rw [split_word V,factor_project,factor_pairing]; rfl
  change re (gram V).permanent -
    re ((gram (V ∘ inl)).permanent * (gram (V ∘ inr)).permanent) = _
  rw [gram_sum,gram_sum,gram_sum,← he]
  simp only [symmSum,pairingSum,changeGap,mul_sub,map_sum,map_sub,sum_sub_distrib]

theorem orbit_zero {v : J → Bool → 𝕜} {ω : 𝕜} {τ : Perm J}
    (h : ∀ j b, v (τ j) b = ω^(if b then 1 else 0 : ℕ) * v j b)
    (x : I ⊕ J → Bool) (hne : ω^level x ≠ 1) : changeGap (word (spine I v)) x = 0 := by
  have e := project_phase id (Equiv.mulRight (shift I τ)) h (fun _ => rfl) x hne
  have f := project_phase blocks (Equiv.mulRight ((1 : Perm I), τ.symm)) h
    (fun t => by ext (i|j) <;> rfl) x hne
  rw [changeGap,e,f,sub_self,mul_zero]

theorem orbit_bound {v : J → Bool → 𝕜} {ω : 𝕜} {τ : Perm J} {t : ℝ}
    (h : ∀ j b, v (τ j) b = ω^(if b then 1 else 0 : ℕ) * v j b)
    (ho : ∀ m : ℕ, 0 < m → m < r → ω^m ≠ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hv : ∀ j b, ‖v j b‖ ≤ t^(if b then 1 else 0 : ℕ))
    (x : I ⊕ J → Bool) : re (changeGap (word (spine I v)) x) ≤ terms I J * (t^2)^r := by
  have hc : 0 ≤ terms I J := by unfold terms; positivity
  have hz : 0 ≤ terms I J * (t^2)^r := by positivity
  by_cases hx : leftOn x
  · by_cases he : level x = 0
    · rwa [changeGap,lowest v x hx he,sub_self,mul_zero,map_zero]
    by_cases hk : level x < r
    · rwa [orbit_zero h x (ho _ (Nat.pos_of_ne_zero he) hk),map_zero]
    apply (re_le_norm _).trans
    rw [changeGap,norm_mul,norm_conj]
    have hb := (norm_sub_le _ _).trans
      (add_le_add (project_bound id ht hv x) (project_bound blocks ht hv x))
    rw [← add_mul] at hb
    apply (mul_le_mul (word_bound ht hv x) hb (norm_nonneg _) (by positivity)).trans
    change t^level x * (terms I J * t^level x) ≤ _
    rw [mul_left_comm,← sq,pow_right_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity)
      (pow_le_one₀ ht ht') (le_of_not_gt hk)) hc
  · rwa [changeGap,supported _ _ hx,map_zero,zero_mul,map_zero]

theorem upper (I : Type) [Fintype I] [DecidableEq I] {v : J → Bool → 𝕜}
    {ω : 𝕜} {τ : Perm J} {t : ℝ}
    (h : ∀ j b, v (τ j) b = ω^(if b then 1 else 0 : ℕ) * v j b)
    (ho : ∀ m : ℕ, 0 < m → m < r → ω^m ≠ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hv : ∀ j b, ‖v j b‖ ≤ t^(if b then 1 else 0 : ℕ)) :
    gap (gram (spine I v)) ≤
      (Fintype.card (I ⊕ J → Bool) * terms I J) * (t^2)^r := by
  rw [gap_expand,mul_assoc,←nsmul_eq_mul,←card_univ,←sum_const]
  exact sum_le_sum (fun x _ => orbit_bound h ho ht ht' hv x)

end Modulus
