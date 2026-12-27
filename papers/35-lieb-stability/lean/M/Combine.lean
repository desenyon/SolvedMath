module
public import M.Basis
@[expose] public section
noncomputable section
namespace Modulus
open Matrix Finset RCLike
open scoped ComplexConjugate
variable {𝕜 : Type} [RCLike 𝕜] {I J D S : Type} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D] [Fintype S] {r : ℕ}

theorem aggregate [Nonempty S] (f : S → ℝ) (hf : ∀ s, 0 ≤ f s)
    {R : ℝ} (h : ∀ s, f s ^ r ≤ R) :
    (∑ s, f s)^r ≤ (Fintype.card S : ℝ)^r * R := by
  obtain ⟨s,_,hs⟩ := exists_max_image univ f univ_nonempty
  have e : ∑ j, f j ≤ Fintype.card S * f s := by
    simpa using sum_le_sum hs
  apply (pow_le_pow_left₀ (sum_nonneg (fun j _ => hf j)) e r).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (h s) (by positivity)

theorem Control.columns (h : Control 𝕜 I D r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : Option I → D → 𝕜, unitRows u → ∀ U : unitaryGroup D 𝕜,
    ∀ i d, (‖(Matrix.of u * U.val) i d‖^2)^r ≤ K * colMass (flatten u * U.val) d := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C^2 * Fintype.card (I → D),by positivity,?_⟩
  intro u hu U i d
  let z := fun j => U.val j d
  have e := pow_le_pow_left₀ (by positivity : 0 ≤ ‖form (u i) z‖ ^ r)
    (h u hu z (unitary_box U d) i) 2
  rw [pow_right_comm,mul_pow] at e
  apply e.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] using!
    sum_mul_sq_le_sq_mul_sq univ (fun _ : I → D => (1 : ℝ)) (fun s => ‖form (flatten u s) z‖)

theorem together (hu : Control 𝕜 I D r) (hv : Control 𝕜 J D r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Option I → D → 𝕜, unitRows u →
      ∀ v : Option J → D → 𝕜, unitRows v →
      ∃ U : unitaryGroup D 𝕜, ∀ i j d,
        (‖(Matrix.of v * U.val) j d * conj ((Matrix.of u * U.val) i d)‖^2)^r ≤
          C * mass (flatten u * (flatten v)ᴴ) := by
  obtain ⟨K,hK,h⟩ := hu.columns
  obtain ⟨L,hL,g⟩ := hv.columns
  refine ⟨K*L,by positivity,?_⟩
  intro u a v b
  obtain ⟨U,he⟩ := spectral_mass (flatten u) (flatten v)
  refine ⟨U,?_⟩
  intro i j d
  rw [norm_mul,norm_conj,mul_comm,mul_pow,mul_pow,he]
  apply (mul_le_mul (h u a U i d) (g v b U j d) (by positivity)
    (mul_nonneg hK (col_nn _ _))).trans
  rw [mul_mul_mul_comm]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK hL)
  exact single_le_sum (f:=fun x => colMass (flatten u * U.val) x * colMass (flatten v * U.val) x) (fun _ _ => mul_nonneg (col_nn _ _) (col_nn _ _)) (mem_univ d)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem entry [Nonempty D] (u : I → D → 𝕜) (v : J → D → 𝕜) (U : unitaryGroup D 𝕜)
    (i : I) (j : J) {R : ℝ}
    (h : ∀ d, (‖(Matrix.of v * U.val) j d * conj ((Matrix.of u * U.val) i d)‖^2)^r ≤ R) :
    (‖∑ d, conj (u i d) * v j d‖^2)^r ≤ (Fintype.card D : ℝ)^(2*r) * R := by
  have he : ∑ d, conj (u i d) * v j d = (Matrix.of v * (Matrix.of u)ᴴ) j i :=
    sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [he,rotate _ _ U,Matrix.mul_apply,← pow_mul]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans
  apply aggregate _ (fun _ => norm_nonneg _)
  intro d
  rw [pow_mul]
  exact h d

end Modulus
