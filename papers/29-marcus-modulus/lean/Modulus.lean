module
public import M.Strict

@[expose] public section
noncomputable section
namespace Modulus
open Matrix
open scoped ComplexOrder

theorem strong_modulus {I : Type} [Fintype I] [dec : DecidableEq I]
    (A : Matrix (I × Bool) (I × Bool) ℂ) (hA : A.PosSemidef)
    (hd : ∀ i, (blk A i i).IsDiag) :
    A.permanent.im = 0 ∧ (outerP A).permanent.im = 0 ∧
    0 ≤ (outerP A).permanent.re ∧
    (outerP A).permanent.re = ‖(outerP A).permanent‖ ∧
    ‖(outerP A).permanent‖ ≤ (modulusP A).permanent ∧
    (modulusP A).permanent ≤ A.permanent.re ∧
    ((∀ i, (blk A i i).PosDef) →
      ((A.permanent = (outerP A).permanent ↔ splitBlocks A) ∧
       (A.permanent.re = (modulusP A).permanent ↔ splitBlocks A))) := by
  let _ : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  rw [show dec = (fun a b : I => LinearOrder.toDecidableEq a b) from Subsingleton.elim _ _]
  clear dec
  obtain ⟨V,rfl⟩ := factor_psd hA
  have hg : (outerP (gram V)).permanent.im = 0 ∧ 0 ≤ (outerP (gram V)).permanent.re := by
    rw [outerP_gram]; exact gram_real _
  have hn : (outerP (gram V)).permanent.re = ‖(outerP (gram V)).permanent‖ := by
    have e : (outerP (gram V)).permanent = ((outerP (gram V)).permanent.re:ℂ) :=
      Complex.ext rfl (by rw [hg.1,Complex.ofReal_im])
    conv_rhs => rw [e,Complex.norm_of_nonneg hg.2]
  have hb := modulus_dominates (gram V)
  refine ⟨(gram_real V).1,hg.1,hg.2,hn,hb,?_⟩
  cases isEmpty_or_nonempty I with
  | inl hem =>
    simp only [permanent_isEmpty,Complex.one_re,le_refl,true_and]
    intro _
    have hs : splitBlocks (gram V) := fun i => isEmptyElim i
    simp [hs]
  | inr hne =>
    by_cases hp : ∀ k, 0 < (gram V k k).re
    · obtain ⟨hc,hs,he⟩ := positive_case hd hp
      have hgc := hn.trans_le hb
      have hle (e : (gram V).permanent = (outerP (gram V)).permanent) :
          (gram V).permanent.re ≤ (modulusP (gram V)).permanent :=
        (congrArg Complex.re e).trans_le hgc
      exact ⟨hc,fun _ => ⟨⟨fun e => hs (hle e),he⟩,
        ⟨fun e => hs e.le,fun h => le_antisymm (hle (he h)) hc⟩⟩⟩
    obtain ⟨ha,_,hc⟩ := vanishing_case hp
    refine ⟨by rw [ha,hc,Complex.zero_re],fun h => (hp ?_).elim⟩
    rintro ⟨i,a⟩
    exact (Complex.pos_iff.mp ((h i).diag_pos (i:=a))).1

end Modulus
