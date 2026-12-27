module
public import M.AllRows
public import M.Pack
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section
noncomputable section
namespace Bases
open Modulus Finset Real Equiv Matrix
open scoped ComplexOrder ComplexConjugate

variable {K H T : Type} [Fintype K] [DecidableEq K] [Fintype H] [Fintype T]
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

def absSum (A : Matrix K K ℂ) (c : H → Perm K) := ∑ g, ∏ i, ‖A (c g i) i‖
def diagMass (A : Matrix K K ℂ) := ∏ i, (A i i).re

variable {p : ℕ} {A : Matrix K K ℂ} {c : H → Perm K} {B : T → Finset K} {w : T → ℝ}
  {α : ℝ}
omit [DecidableEq K] in
theorem norm_reverse (V : K → K → ℂ) (i j : K) :
    ‖gram V j i‖ = ‖gram V i j‖ := rev _ _

theorem corr_power (hp : Good p) (ha : A.PosSemidef) (hu : ∀ i, A i i = 1) :
    0 < A.permanent.re ∧ ∏ i, ∑ j, ‖A i j‖ ^ p ≤ A.permanent.re ^ 2 := by
  obtain ⟨V,rfl⟩ := factor_psd ha
  cases isEmpty_or_nonempty K with
  | inl h => simp [permanent_isEmpty]
  | inr h => exact row_power hp (V:=V) hu

theorem unit_bound (hp : Good p) (hα : 0 ≤ α) (hn : (p:ℝ)*α ≤ 1)
    (h : Packing (fun g i => c g i) B w α) {V : K → K → ℂ} (hu : ∀ i, normalized (V i)) :
    absSum (gram V) c ≤ (gram V).permanent.re ^ (2*α) := by
  cases isEmpty_or_nonempty K with
  | inl hK =>
    have ht : ∃ t, 0 < w t := by
      by_contra! ht
      linarith [sum_nonpos (s:=univ) (f:=w) fun t _ => ht t,h.total]
    obtain ⟨t,_⟩ := ht
    have : Subsingleton H := ⟨fun g k => h.det t g k (fun i => isEmptyElim i)⟩
    simp only [absSum,Finset.prod_of_isEmpty,sum_const,card_univ,nsmul_eq_mul,mul_one,
      permanent_isEmpty,Complex.one_re,Real.one_rpow]
    exact_mod_cast (Fintype.card_le_one_iff_subsingleton (α:=H)).mpr this
  | inr hK =>
    have hh (i : K) : 1 ≤ ∑ j, overlap (V i) (V j)^p := by
      have hd : overlap (V i) (V i) = 1 := by
        rw [overlap,show dot (V i) (V i) = 1 from hu i,norm_one]
      apply le_trans _ (single_le_sum (f:=fun j => overlap (V i) (V j)^p)
        (fun j _ => pow_nonneg (nn _ _) _) (mem_univ i))
      rw [hd,one_pow]
    have he := bounded_sum h hn (fun i j => overlap (V i) (V j)) (fun _ _ => nn _ _)
      (fun i j => cap (hu i) (hu j)) hh
    have hg := row_power hp hu
    have e : absSum (gram V) c = ∑ g, ∏ i, overlap (V i) (V (c g i)) :=
      sum_congr rfl fun _ _ => prod_congr rfl fun _ _ => norm_reverse _ _ _
    rw [e,show (2:ℝ) = ↑(2:ℕ) by norm_num,Real.rpow_natCast_mul hg.1.le]
    exact he.trans (Real.rpow_le_rpow (prod_nonneg fun i _ => zero_le_one.trans (hh i)) hg.2 hα)

end Bases
