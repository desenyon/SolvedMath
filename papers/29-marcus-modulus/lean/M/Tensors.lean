module
public import M.Sym

@[expose] public section
noncomputable section
namespace Modulus
open Equiv Finset Complex Matrix
open scoped ComplexConjugate

variable {K D : Type} [Fintype K] [DecidableEq K] [Fintype D]

def word (V : K → D → ℂ) (x : K → D) := ∏ i, V i (x i)

def gram (V : K → D → ℂ) : Matrix K K ℂ :=
  Matrix.of fun i j => ∑ d, conj (V i d)*V j d

omit [Fintype K] [DecidableEq K] in
@[simp] theorem gram_apply (V : K → D → ℂ) (i j : K) :
    gram V i j = ∑ d, conj (V i d)*V j d := rfl

theorem gram_sum (V : K → D → ℂ) :
    (gram V).permanent = symmSum (word V) := by
  rw [symmSum_expand,permanent]
  apply sum_congr rfl
  intro σ _
  simp only [gram_apply]
  rw [Fintype.prod_sum (κ:=fun _ => D)]
  symm
  apply Fintype.sum_equiv (arrowCongr σ.symm (Equiv.refl D))
  intro x
  change conj (word V x)*word V (x ∘ σ) =
    ∏ i, conj (V (σ i) (x (σ i)))*V i (x (σ i))
  rw [prod_mul_distrib,Equiv.prod_comp σ (fun i => conj (V i (x i)))]
  rw [word,map_prod]
  rfl

theorem full_norm (F : (K → D) → ℂ) :
    (Fintype.card (Perm K):ℂ) * symmSum F =
    ↑(∑ x, normSq (project id F x)) := by
  rw [symmSum,←pull id F _ (fun t x => full_invariant F t x),pairingSum,ofReal_sum]
  apply sum_congr rfl
  intro x _
  rw [mul_comm,mul_conj]

theorem gram_real (V : K → D → ℂ) :
    (gram V).permanent.im = 0 ∧ 0 ≤ (gram V).permanent.re := by
  have h := full_norm (word V)
  have hn : (0:ℝ) ≤ ∑ x, normSq (project id (word V) x) := sum_nonneg fun _ _ => normSq_nonneg _
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  have hp : 0 < (Fintype.card (Perm K) : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [mul_im,mul_re,natCast_im,natCast_re,ofReal_im,ofReal_re,zero_mul,sub_zero,
    add_zero] at hr hi
  rw [gram_sum]
  exact ⟨(mul_eq_zero.mp hi).resolve_left hp.ne',nonneg_of_mul_nonneg_right (hr.symm ▸ hn) hp⟩

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def blocks (γ : Perm I × Perm J) := sumCongr γ.1 γ.2

omit [Fintype D] in
theorem factor_project (F : (I → D) → ℂ) (G : (J → D) → ℂ) :
    project blocks (separate F G) = separate (project id F) (project id G) := by
  funext x
  unfold project separate
  rw [Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  rfl

omit [Fintype D] [DecidableEq I] [DecidableEq J] in
theorem split_word (V : I ⊕ J → D → ℂ) :
    word V = separate (word (V ∘ Sum.inl)) (word (V ∘ Sum.inr)) := by
  funext x
  exact Fintype.prod_sum_type _

theorem factor_pairing (F U : (I → D) → ℂ) (G W : (J → D) → ℂ) :
    pairingSum (separate F G) (separate U W) = pairingSum F U * pairingSum G W := by
  simp only [pairingSum,sum_mul,mul_sum]
  rw [sum_comm,←Fintype.sum_prod_type (fun z : (I → D) × (J → D) =>
    conj (F z.1) * U z.1 * (conj (G z.2)*W z.2))]
  apply Fintype.sum_equiv (sumArrowEquivProdArrow I J D)
  intro x
  change conj (F (x ∘ Sum.inl) * G (x ∘ Sum.inr)) * (U (x ∘ Sum.inl) * W (x ∘ Sum.inr)) =
    conj (F (x ∘ Sum.inl)) * U (x ∘ Sum.inl) * (conj (G (x ∘ Sum.inr))*W (x ∘ Sum.inr))
  rw [map_mul]; ring

end Modulus
