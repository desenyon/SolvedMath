module
public import M.Lieb
public import M.Mark

@[expose] public section
noncomputable section
namespace Remainder
open Finset Equiv Modulus
open scoped ComplexConjugate

variable {K H B : Type} [Fintype K] [DecidableEq K] [Fintype H] [Fintype B]

def weighted (c : Perm K → ℝ) (F : (K → B) → ℂ) (x : K → B) :=
  ∑ σ : Perm K, (c σ:ℂ)*F (x ∘ σ)

omit [Fintype B] [Fintype H] in
theorem weighted_inv (c : Perm K → ℝ) (e : H → Perm K)
    (hl : ∀ t σ, c (e t * σ) = c σ) (F : (K → B) → ℂ) (t : H) (x : K → B) :
    weighted c F (x ∘ e t) = weighted c F x := by
  apply Fintype.sum_equiv (Equiv.mulLeft (e t))
  intro σ
  change (c σ:ℂ)*_ = (c (e t * σ):ℂ)*_
  rw [hl]
  rfl

omit [Fintype B] in
theorem weighted_proj (c : Perm K → ℝ) (e : H → Perm K)
    (hr : ∀ t σ, c (σ * e t) = c σ) (F : (K → B) → ℂ) (x : K → B) :
    weighted c (project e F) x = Fintype.card H * weighted c F x := by
  unfold weighted project
  simp only [mul_sum]
  rw [sum_comm]
  have he (t : H) : (∑ σ : Perm K, (c σ:ℂ) * F ((x ∘ σ) ∘ e t)) = weighted c F x := by
    apply Fintype.sum_equiv (Equiv.mulRight (e t))
    intro σ
    change (c σ:ℂ)*_ = (c (σ * e t):ℂ)*_
    rw [hr]
    rfl
  rw [sum_congr rfl (fun t _ => he t),sum_const,card_univ,nsmul_eq_mul]
  unfold weighted
  rw [mul_sum]

theorem weighted_scale (c : Perm K → ℝ) (e : H → Perm K)
    (hl : ∀ t σ, c (e t * σ) = c σ) (hr : ∀ t σ, c (σ * e t) = c σ)
    (F : (K → B) → ℂ) :
    pairingSum (project e F) (weighted c (project e F)) =
      Fintype.card H * (Fintype.card H * pairingSum F (weighted c F)) := by
  rw [pull e F _ (weighted_inv c e hl _)]
  congr 1
  simp only [pairingSum,weighted_proj c e hr,mul_sum,mul_left_comm (conj _) (Fintype.card H:ℂ)]

theorem weighted_sum (c : Perm K → ℝ) (F : (K → B) → ℂ) :
    pairingSum F (weighted c F) =
      ∑ σ : Perm K, (c σ:ℂ) * ∑ x, conj (F x)*F (x ∘ σ) := by
  simp only [pairingSum,weighted,mul_sum,mul_left_comm (conj _) (↑(c _):ℂ)]
  rw [sum_comm]

theorem weighted_pos [Nonempty H] (V : K → B → ℂ) (c : Perm K → ℝ) (e : H → Perm K)
    (hl : ∀ t σ, c (e t * σ) = c σ) (hr : ∀ t σ, c (σ * e t) = c σ)
    (hc : ∀ σ, 0 ≤ c σ)
    (hf : ∀ σ : Perm K, 0 ≤ (∑ x, conj (project e (word V) x) *
      project e (word V) (x ∘ σ)).re) :
    0 ≤ (∑ σ : Perm K, (c σ:ℂ)*term (gram V) σ).re := by
  simp only [gram_term,←weighted_sum]
  have p : (0:ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have u := weighted_scale c e hl hr (word V)
  have b : 0 ≤ (pairingSum (project e (word V)) (weighted c (project e (word V)))).re := by
    rw [weighted_sum,Complex.re_sum]
    refine sum_nonneg fun σ _ => ?_
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_nonneg (hc σ) (hf σ)
  rw [u] at b
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at b
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right b p) p

end Remainder
