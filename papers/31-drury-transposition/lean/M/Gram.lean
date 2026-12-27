module
public import M.Lieb
public import M.Cloud
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section
noncomputable section
namespace Transposition
open Matrix Finset Modulus Sum
open scoped ComplexConjugate ComplexOrder
variable {K D : Type} [Fintype K] [DecidableEq K] [Fintype D]
def realDiag (w : K → ℝ) : Matrix K K ℂ := diagonal (Complex.ofReal ∘ w)

omit [Fintype K] in
theorem realDiag_star (w : K → ℝ) : (realDiag w)ᴴ = realDiag w := by
  simp [realDiag,Function.comp_def]
theorem factor_psd {A : Matrix K K ℂ} (h : A.PosSemidef) : ∃ V : K → K → ℂ, A = gram V := by
  let U : Matrix K K ℂ := h.1.eigenvectorUnitary
  let b := fun i => Real.sqrt (h.1.eigenvalues i)
  let M := realDiag b * Uᴴ
  refine ⟨fun i d => M d i,?_⟩
  change A = Mᴴ * M
  have e : realDiag b * realDiag b = realDiag h.1.eigenvalues := by
    unfold realDiag
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [Function.comp_apply,←Complex.ofReal_mul,b,Real.mul_self_sqrt (h.eigenvalues_nonneg i)]
  unfold M
  rw [conjTranspose_mul,conjTranspose_conjTranspose,realDiag_star,Matrix.mul_assoc,
    ←Matrix.mul_assoc (realDiag b),e,←Matrix.mul_assoc]
  exact h.1.spectral_theorem
theorem real_factor {A : Matrix K K ℝ} (h : A.PosSemidef) :
    ∃ U : Matrix K K ℝ, A = Uᴴ * U := by
  let M : Matrix K K ℝ := h.1.eigenvectorUnitary
  let b := fun i => Real.sqrt (h.1.eigenvalues i)
  have e : diagonal b * diagonal b = diagonal h.1.eigenvalues := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (h.eigenvalues_nonneg _)
  refine ⟨diagonal b * Mᴴ,?_⟩
  rw [conjTranspose_mul,conjTranspose_conjTranspose,diagonal_conjTranspose]
  rw [star_trivial,Matrix.mul_assoc,←Matrix.mul_assoc (diagonal b),e,←Matrix.mul_assoc]
  exact h.1.spectral_theorem
def liftA (A : Matrix K K ℝ) := A.map Complex.ofReal
theorem per_lift (A : Matrix K K ℝ) :
    (liftA A).permanent = (A.permanent:ℂ) := by
  simp [permanent,liftA]

theorem lift_gram {A : Matrix K K ℝ} (h : A.PosSemidef) :
    ∃ V : K → K → ℂ, liftA A = gram V := by
  obtain ⟨U,e⟩ := real_factor h
  refine ⟨fun i j => (U j i:ℂ),?_⟩
  ext i j : 1
  rw [e]
  simp [liftA,mul_apply]

omit [DecidableEq K] in
theorem gram_psd (V : K → D → ℂ) : (gram V).PosSemidef :=
  posSemidef_conjTranspose_mul_self (Matrix.of fun d i => V i d)

theorem lift_psd {A : Matrix K K ℝ} (h : A.PosSemidef) : (liftA A).PosSemidef := by
  obtain ⟨V,e⟩ := lift_gram h
  rw [e]; exact gram_psd V

theorem positive_fin [Nonempty D] {n : ℕ} (V : Fin n → D → ℂ)
    (h : ∀ i, 0 < (gram V i i).re) : 0 < (gram V).permanent.re := by
  induction n with
  | zero => rw [permanent_isEmpty,Complex.one_re]; exact zero_lt_one
  | succ n ih =>
    let e : Fin n ⊕ Fin 1 ≃ Fin (n+1) := finSumFinEquiv
    have a := lieb V e
    rw [permanent_unique (gram (V ∘ e ∘ inr))] at a
    exact lt_of_lt_of_le (mul_pos (ih (V ∘ e ∘ inl) (fun i => h _)) (h (e (inr default)))) a

theorem per_positive [Nonempty K] {A : Matrix K K ℂ} (h : A.PosSemidef)
    (hd : ∀ i, 0 < (A i i).re) : 0 < A.permanent.re := by
  obtain ⟨V,rfl⟩ := factor_psd h
  let e := (Fintype.equivFin K).symm
  rw [←gram_relabel V e]
  exact positive_fin _ (fun i => hd _)

end Transposition
