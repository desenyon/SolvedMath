module
public import M.Transfer

@[expose] public section
noncomputable section
namespace Modulus
open Equiv Finset Matrix RCLike Sum
open scoped ComplexConjugate
variable {𝕜 : Type} [RCLike 𝕜] {I J : Type} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

def countTrue (x : J → Bool) := ∑ j, if x j then 1 else 0

def leftOn (x : I ⊕ J → Bool) := ∀ i, x (inl i) = true

def level (x : I ⊕ J → Bool) := countTrue x - Fintype.card I

def spine (I : Type) (v : J → Bool → 𝕜) : I ⊕ J → Bool → 𝕜 :=
  Sum.elim (fun _ b => if b then 1 else 0) v

omit [DecidableEq I] [DecidableEq J] in
theorem supported (v : J → Bool → 𝕜) (x : I ⊕ J → Bool)
    (h : ¬leftOn x) : word (spine I v) x = 0 := by
  unfold leftOn at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  apply prod_eq_zero (mem_univ (inl i))
  simp [spine,hi]

omit [DecidableEq I] [DecidableEq J] in
theorem level_eq {x : I ⊕ J → Bool} (h : leftOn x) :
    level x = countTrue (x ∘ inr) := by
  unfold leftOn at h
  unfold level countTrue
  rw [Fintype.sum_sum_type]
  simp [h]

omit [DecidableEq I] [DecidableEq J] in
theorem level_perm (x : I ⊕ J → Bool) (σ : Perm (I ⊕ J)) : level (x ∘ σ) = level x := by
  unfold level countTrue
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp σ (fun j => if x j then 1 else 0)]

omit [DecidableEq I] [DecidableEq J] in
theorem spine_eval (v : J → Bool → 𝕜) (x : I ⊕ J → Bool)
    (h : leftOn x) : word (spine I v) x = word v (x ∘ inr) := by
  unfold leftOn at h
  simp [word,spine,Fintype.prod_sum_type,h]

omit [DecidableEq I] [DecidableEq J] in
theorem word_bound {t : ℝ} (ht : 0 ≤ t) {v : J → Bool → 𝕜}
    (hv : ∀ j b, ‖v j b‖ ≤ t^(if b then 1 else 0 : ℕ)) (x : I ⊕ J → Bool) :
    ‖word (spine I v) x‖ ≤ t^level x := by
  by_cases h : leftOn x
  · rw [spine_eval _ _ h,level_eq h,word,norm_prod,countTrue,←prod_pow_eq_pow_sum]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hv j _)
  · rw [supported _ _ h,norm_zero]
    exact pow_nonneg ht _

def shift (I : Type) (τ : Perm J) := sumCongr (Equiv.refl I) τ.symm

omit [DecidableEq I] [DecidableEq J] in
theorem phased {v : J → Bool → 𝕜} {ω : 𝕜} {τ : Perm J}
    (h : ∀ j b, v (τ j) b = ω^(if b then 1 else 0 : ℕ) * v j b)
    (x : I ⊕ J → Bool) :
    word (spine I v) (x ∘ shift I τ) = ω^level x * word (spine I v) x := by
  by_cases hx : leftOn x
  · rw [spine_eval _ _ (show leftOn (x ∘ shift I τ) from hx),spine_eval _ _ hx,level_eq hx]
    unfold word
    rw [← Equiv.prod_comp τ (fun j => v j (((x ∘ shift I τ) ∘ inr) j))]
    simp only [Function.comp_apply,shift,sumCongr_apply,h,Sum.map_inr,symm_apply_apply,
      prod_mul_distrib,prod_pow_eq_pow_sum,countTrue]
  · rw [supported _ _ hx,supported _ _ (show ¬leftOn (x ∘ shift I τ) from hx),mul_zero]


variable {H : Type} [Fintype H]
omit [DecidableEq I] [DecidableEq J] in
theorem project_phase (e : H → Perm (I ⊕ J)) (a : Perm H)
    {v : J → Bool → 𝕜} {ω : 𝕜} {τ : Perm J}
    (h : ∀ j b, v (τ j) b = ω^(if b then 1 else 0 : ℕ) * v j b)
    (ha : ∀ t, e (a t) = e t * shift I τ)
    (x : I ⊕ J → Bool) (hne : ω^level x ≠ 1) :
    project e (word (spine I v)) x = 0 := by
  have he : project e (word (spine I v)) x = ω^level x * project e (word (spine I v)) x := by
    unfold project
    rw [mul_sum]
    apply Fintype.sum_equiv a.symm
    intro t
    have eq := ha (a.symm t)
    rw [apply_symm_apply] at eq
    rw [eq,show x ∘ ⇑(e (a.symm t) * shift I τ) = (x ∘ e (a.symm t)) ∘ shift I τ from rfl,
      phased h,level_perm]
  exact (mul_eq_zero.mp (show (ω^level x-1) * project e (word (spine I v)) x = 0 by
    rw [sub_mul,one_mul,← he,sub_self])).resolve_left (sub_ne_zero.mpr hne)

omit [DecidableEq I] [DecidableEq J] in
theorem project_bound (e : H → Perm (I ⊕ J)) {t : ℝ} (ht : 0 ≤ t)
    {v : J → Bool → 𝕜} (hv : ∀ j b, ‖v j b‖ ≤ t^(if b then 1 else 0 : ℕ))
    (x : I ⊕ J → Bool) :
    ‖project e (word (spine I v)) x‖ ≤ Fintype.card H * t^level x := by
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul,← card_univ,←sum_const]
  apply sum_le_sum
  intro i _
  simpa only [level_perm] using word_bound ht hv (x ∘ e i)

omit [DecidableEq I] [DecidableEq J] in
theorem pure {x : I ⊕ J → Bool} (hx : leftOn x) (hz : level x = 0) :
    x = Sum.isLeft := by
  rw [level_eq hx,countTrue] at hz
  funext i
  cases i with
  | inl i => exact hx i
  | inr j =>
    have h := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz j (mem_univ _)
    cases e : x (inr j) <;> simp_all

theorem lowest (v : J → Bool → 𝕜) (x : I ⊕ J → Bool) (hx : leftOn x) (hz : level x = 0) :
    project id (word (spine I v)) x = project blocks (word (spine I v)) x := by
  unfold project
  symm
  rw [← sum_image (f:=fun σ : Perm (I ⊕ J) => word (spine I v) (x ∘ σ))
    (g:=blocks) (show Set.InjOn (blocks (I:=I) (J:=J)) _ from blocks_inj.injOn)]
  apply sum_subset (subset_univ _)
  intro σ _ hs
  apply supported
  intro hh
  have h0 := pure hh (by rw [level_perm,hz])
  have h : ∀ i, (σ i).isLeft = i.isLeft := by
    rw [pure hx hz] at h0
    exact fun i => congrFun h0 i
  obtain ⟨γ,hγ⟩ := split_perm h
  exact hs (mem_image.mpr ⟨γ,mem_univ _,hγ.symm⟩)

end Modulus
