module
public import M.Combine

@[expose] public section
noncomputable section
namespace Modulus
open Matrix Finset RCLike Sum Equiv
open scoped ComplexConjugate ComplexOrder
variable {𝕜 : Type} [RCLike 𝕜] {I J D K : Type} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D] [Fintype K] [DecidableEq K] {r : ℕ}

omit [DecidableEq I] [DecidableEq J] in
theorem mass_nn (X : Matrix I J 𝕜) : 0 ≤ mass X :=
  sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))

theorem gram_estimate [Nonempty D] (ha : Control 𝕜 I D r) (hb : Control 𝕜 J D r) :
    ∃ c : ℝ, 0 < c ∧ ∀ V : Option I ⊕ Option J → D → 𝕜, unitRows V →
      c * mass ((gram V).submatrix inl inr) ^ r ≤ gap (gram V) := by
  obtain ⟨C,hC,h⟩ := together ha hb
  let L := (Fintype.card (Option I) : ℝ)^r * ((Fintype.card (Option J) : ℝ)^r *
    ((Fintype.card D : ℝ)^(2*r) * C))
  have hl : 0 ≤ L := by unfold L; positivity
  have ht : 0 < coeff (Option I) (Option J) := by unfold coeff; positivity
  refine ⟨((L+1)*coeff (Option I) (Option J))⁻¹, by positivity, ?_⟩
  intro V hV
  let u := V ∘ (@Sum.inl (Option I) (Option J))
  let v := V ∘ (@Sum.inr (Option I) (Option J))
  obtain ⟨U,he⟩ := h u (fun i => hV (inl i)) v (fun j => hV (inr j))
  let Z := mass (flatten u * (flatten v)ᴴ)
  have h1 : mass ((gram V).submatrix inl inr) ^ r ≤ L * Z := by
    unfold L
    rw [mul_assoc, mul_assoc _ _ Z,mul_assoc _ C Z]
    apply aggregate _ (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
    intro i
    apply aggregate _ (fun _ => sq_nonneg _)
    intro j
    exact entry u v U i j (he i j)
  rw [inv_mul_le_iff₀ (by positivity),mul_assoc]
  exact h1.trans (mul_le_mul (by linarith) (exchange_bound V) (mass_nn _) (by positivity))

def realDiag (w : K → ℝ) : Matrix K K 𝕜 := diagonal (ofReal ∘ w)

omit [Fintype K] in
theorem realDiag_star (w : K → ℝ) : (realDiag w : Matrix K K 𝕜)ᴴ = realDiag w := by
  simp [realDiag,Function.comp_def]

theorem factor_psd {A : Matrix K K 𝕜} (h : A.PosSemidef) : ∃ V : K → K → 𝕜, A = gram V := by
  let U : Matrix K K 𝕜 := h.1.eigenvectorUnitary
  let b := fun i => Real.sqrt (h.1.eigenvalues i)
  let M := realDiag b * Uᴴ
  refine ⟨fun i d => M d i,?_⟩
  change A = Mᴴ * M
  have e : (realDiag b : Matrix K K 𝕜) * realDiag b = realDiag h.1.eigenvalues := by
    unfold realDiag
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [Function.comp_apply,←RCLike.ofReal_mul,b,Real.mul_self_sqrt (h.eigenvalues_nonneg i)]
  unfold M
  rw [conjTranspose_mul,conjTranspose_conjTranspose,realDiag_star,Matrix.mul_assoc,
    ←Matrix.mul_assoc (realDiag b),e,←Matrix.mul_assoc]
  exact h.1.spectral_theorem

theorem relabel {R : Type} [CommSemiring R] (A : Matrix K K R) (f : I ≃ K) :
    (A.submatrix f f).permanent = A.permanent := by
  apply Fintype.sum_equiv (Equiv.permCongr f)
  intro σ
  apply Fintype.prod_equiv f
  intro i
  simp [Equiv.permCongr_apply]

theorem transfer {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty (A ⊕ B)] (e : Option I ≃ A) (f : Option J ≃ B)
    (ha : Control 𝕜 I (A ⊕ B) r) (hb : Control 𝕜 J (A ⊕ B) r) :
    ∃ c : ℝ, 0 < c ∧ ∀ H : Matrix (A ⊕ B) (A ⊕ B) 𝕜, H.PosSemidef →
      (∀ i, H i i = 1) → c * mass (H.submatrix inl inr) ^ r ≤ gap H := by
  obtain ⟨c,hc,h⟩ := gram_estimate ha hb
  refine ⟨c,hc,?_⟩
  intro H hh hd
  obtain ⟨V,rfl⟩ := factor_psd hh
  let E := sumCongr e f
  have hm : mass ((gram (V ∘ E)).submatrix inl inr) =
      mass ((gram V).submatrix inl inr) := by
    apply Fintype.sum_equiv e
    intro i
    apply Fintype.sum_equiv f
    intro j
    rfl
  have hg : gap (gram (V ∘ E)) = gap (gram V) := by
    unfold gap
    rw [← relabel (gram V) E,← relabel ((gram V).submatrix inl inl) e,
      ← relabel ((gram V).submatrix inr inr) f]
    rfl
  rw [← hm,← hg]
  exact h _ (fun i => hd (E i))

end Modulus
