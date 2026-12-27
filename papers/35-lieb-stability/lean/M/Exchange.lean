module
public import M.Lieb

@[expose] public section
noncomputable section
namespace Modulus
open Matrix Equiv Finset RCLike Sum
open scoped ComplexConjugate
variable {𝕜 : Type} [RCLike 𝕜]
variable {K H D : Type} [Fintype K] [DecidableEq K] [Fintype H] [Fintype D]
theorem retained (e : H → Perm K) (he : Function.Injective e)
    (F : (K → D) → 𝕜)
    (inv : ∀ t x, project e F (x ∘ e t) = project e F x)
    (hn : ∀ σ : Perm K, 0 ≤ re (∑ x, conj (project e F x)*project e F (x ∘ σ)))
    (τ : Perm K) (hτ : ∀ t, e t ≠ τ) :
    re (∑ x, conj (project e F x)*project e F (x ∘ τ)) ≤
      (Fintype.card H : ℝ)^2 * (re (symmSum F) - re (pairingSum F (project e F))) := by
  let Q := fun σ : Perm K => ∑ x, conj (project e F x)*project e F (x ∘ σ)
  have h : re (Q τ) + re (∑ t, Q (e t)) ≤ re (symmSum (project e F)) := by
    rw [symmSum_expand]
    change re (Q τ) + re (∑ t, Q (e t)) ≤ re (∑ σ, Q σ)
    rw [map_sum re (fun t => Q (e t)),map_sum re Q]
    have ht : τ ∉ univ.image e := by simpa using hτ
    have him := sum_le_univ_sum_of_nonneg (s:=insert τ (univ.image e)) (f:=fun σ => re (Q σ)) hn
    rw [sum_insert ht,sum_image he.injOn] at him
    exact him
  have hq (t : H) : Q (e t) = pairingSum (project e F) (project e F) := by
    simp only [Q,inv,pairingSum]
  simp only [hq,sum_const,card_univ,nsmul_eq_mul,full_scale,pull e F _ inv,
    mul_re,natCast_re,natCast_im,zero_mul,sub_zero] at h
  rw [mul_sub,sq,mul_assoc,mul_assoc]
  exact le_sub_iff_add_le.mpr h

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
theorem separate_pos [Nonempty D] (F : (I → D) → 𝕜) (G : (J → D) → 𝕜)
    (σ : Perm (I ⊕ J)) : 0 ≤ re (∑ x, conj (project blocks (separate F G) x) *
      project blocks (separate F G) (x ∘ σ)) := by
  obtain ⟨τ,γ,h,he⟩ := block_factor σ
  have e (x : I ⊕ J → D) : project blocks (separate F G) (x ∘ σ) =
      project blocks (separate F G) (x ∘ τ) := by
    have eq : x ∘ σ = (x ∘ τ) ∘ blocks γ := by
      funext i
      exact congrArg x (he i)
    rw [eq,block_inv]
  simp only [e]
  rw [factor_project]
  exact cross_pos _ _ h

def splitOpt (I D : Type) : (Option I → D) ≃ (I → D) × D where
  toFun x := (x ∘ some, x none)
  invFun p i := i.elim p.2 p.1
  left_inv x := by funext i; cases i <;> rfl
  right_inv p := rfl

def exchange (I J : Type) [DecidableEq I] [DecidableEq J] : Perm (Option I ⊕ Option J) :=
  Equiv.swap (inl none) (inr none)

omit [Fintype I] [Fintype J] in
theorem extra (t : Perm (Option I) × Perm (Option J)) : blocks t ≠ exchange I J := by
  intro e
  have h := DFunLike.congr_fun e (inl none)
  simp [blocks, exchange] at h

def slices (F : (Option I → D) → 𝕜) : Matrix (I → D) D 𝕜 :=
  Matrix.of fun s d => F (fun i => i.elim d s)

def mass {A B : Type} [Fintype A] [Fintype B] (X : Matrix A B 𝕜) : ℝ :=
  ∑ s, ∑ t, ‖X s t‖ ^ 2

omit [Fintype D] [Fintype I] [Fintype J] in
theorem exchange_apply (F : (Option I → D) → 𝕜) (G : (Option J → D) → 𝕜)
    (x : Option I ⊕ Option J → D) :
    separate F G (x ∘ exchange I J) =
      slices F (fun i => x (inl (some i))) (x (inr none)) *
      slices G (fun j => x (inr (some j))) (x (inl none)) := by
  unfold separate slices
  simp only [Matrix.of_apply]
  congr 2 <;> funext i <;> cases i <;> simp [exchange,Equiv.swap_apply_def]


theorem exchange_mass (F : (Option I → D) → 𝕜) (G : (Option J → D) → 𝕜) :
    re (∑ x, conj (separate F G x) * separate F G (x ∘ exchange I J)) =
      mass (slices F * (slices G)ᴴ) := by
  let E := (sumArrowEquivProdArrow (Option I) (Option J) D).trans
    (((splitOpt I D).prodCongr (splitOpt J D)).trans (prodProdProdComm _ _ _ _))
  rw [← E.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,map_sum,mass]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro t _
  rw [← ofReal_re (K:=𝕜) (‖_‖ ^ 2),ofReal_pow,← RCLike.conj_mul,Matrix.mul_apply]
  simp only [map_sum,map_mul,Matrix.conjTranspose_apply, starRingEnd_apply,star_star,
    sum_mul,mul_sum,map_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro e _
  rw [exchange_apply]
  apply congrArg
  change star (slices F s d * slices G t e) * (slices F s e * slices G t d) = _
  rw [star_mul]
  ring

def coeff (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] : ℝ :=
  (Fintype.card (Perm I × Perm J) : ℝ)^2

def gap (A : Matrix (I ⊕ J) (I ⊕ J) 𝕜) : ℝ :=
  re A.permanent - re ((A.submatrix inl inl).permanent * (A.submatrix inr inr).permanent)

def flatten (u : Option I → D → 𝕜) := slices (project id (word u))

theorem exchange_bound [Nonempty D] (V : Option I ⊕ Option J → D → 𝕜) :
    mass (flatten (V ∘ inl) * (flatten (V ∘ inr))ᴴ) ≤
      coeff (Option I) (Option J) * gap (gram V) := by
  let F := word (V ∘ inl)
  let G := word (V ∘ inr)
  have h := retained blocks blocks_inj _ (block_inv F G) (separate_pos F G) _ extra
  rw [factor_project,exchange_mass,factor_pairing] at h
  change _ ≤ _ * (re (gram V).permanent -
    re ((gram (V ∘ inl)).permanent * (gram (V ∘ inr)).permanent))
  rw [gram_sum,gram_sum,gram_sum,split_word]
  exact h

end Modulus
