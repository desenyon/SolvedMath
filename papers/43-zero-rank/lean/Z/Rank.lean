module
public import Z.Base
@[expose] public section
noncomputable section
namespace Vanish
open Matrix Finset Module Submodule
variable {I U : Type} [Fintype I] [Fintype U]

theorem separated (A : Mat I) (D : Mat U) :
    (fromBlocks A 0 0 D).rank = A.rank + D.rank := by
  let e := LinearEquiv.sumArrowLequivProdArrow I U ℚ ℚ
  let M := fromBlocks A 0 0 D
  have h : e.toLinearMap.comp M.mulVecLin =
      (A.mulVecLin.prodMap D.mulVecLin).comp e.toLinearMap := by
    ext x
    all_goals simp only [LinearMap.comp_apply, mulVecLin_apply, M,
      fromBlocks_mulVec, zero_mulVec, add_zero, zero_add]
    all_goals rfl
  unfold Matrix.rank
  rw [← e.finrank_map_eq M.mulVecLin.range, ← LinearMap.range_comp, h,
    LinearMap.range_comp_of_range_eq_top _ e.range, LinearMap.range_prodMap,
    (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]

def encode (K : Mat I) : Mat I := Matrix.of fun i j => 1-2*K i j

theorem range_encode (K : Mat I)
    (h : (1 : I → ℚ) ∈ (encode K).mulVecLin.range) :
    (encode K).mulVecLin.range = K.mulVecLin.range ⊔ ℚ ∙ (1 : I → ℚ) := by
  have e (x : I → ℚ) : (encode K).mulVecLin x =
      (∑ i, x i) • (1 : I → ℚ) - (2:ℚ) • K.mulVecLin x := by
    ext i
    simp [mulVec,dotProduct, encode,sub_mul,mul_assoc,sum_sub_distrib,mul_sum]
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    rw [e]
    exact sub_mem (smul_mem _ _ (show (1 : I → ℚ) ∈ K.mulVecLin.range ⊔ ℚ ∙ (1:I → ℚ) from Submodule.mem_sup_right (mem_span_singleton_self _)))
      (smul_mem _ _ (Submodule.mem_sup_left (LinearMap.mem_range_self _ x)))
  refine sup_le ?_ ((span_singleton_le_iff_mem _ _).mpr h)
  rintro _ ⟨x,rfl⟩
  have g := sub_mem (smul_mem _ (∑ i, x i) h) (LinearMap.mem_range_self (encode K).mulVecLin x)
  rw [e,sub_sub_cancel] at g
  simpa only [smul_smul,show (1/2:ℚ)*2=1 by norm_num,one_smul] using smul_mem _ (1/2:ℚ) g

theorem rank_blank (K : Mat I) (j : I) (h : ∀ i, K i j = 0) (g : ∀ i, K j i = 0) :
    (encode K).rank = K.rank+1 := by
  classical
  have he : (1 : I → ℚ) ∈ (encode K).mulVecLin.range := by
    refine ⟨Pi.single j 1, ?_⟩
    ext i
    simp [mulVec, dotProduct_single, encode,h]
  have hn : (1 : I → ℚ) ∉ K.mulVecLin.range := by
    rintro ⟨x,hx⟩
    simpa [mulVec, dotProduct,g] using congrFun hx j
  unfold Matrix.rank
  rw [range_encode _ he, finrank_sup_span_singleton hn]

theorem rank_regular (K : Mat I) (v : I → ℚ) (h : K *ᵥ v = 1)
    (hs : (∑ i, v i) ≠ 2) : (encode K).rank = K.rank := by
  have e : (encode K).mulVecLin v = ((∑ i, v i) - 2) • (1 : I → ℚ) := by
    ext i
    have g := congrFun h i
    simp [mulVec,dotProduct] at g
    simp [mulVec,dotProduct, encode,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,g]
  have he : (1 : I → ℚ) ∈ (encode K).mulVecLin.range := by
    have u := LinearMap.mem_range_self (encode K).mulVecLin v
    rw [e] at u
    simpa only [inv_smul_smul₀ (sub_ne_zero.mpr hs)] using
      smul_mem _ ((∑ i, v i) - 2)⁻¹ u
  unfold Matrix.rank
  rw [range_encode _ he,sup_eq_left.mpr ((span_singleton_le_iff_mem (1 : I → ℚ) K.mulVecLin.range).mpr ⟨v,h⟩)]
