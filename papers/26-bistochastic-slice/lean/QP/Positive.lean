module
public import QP.Gamma
public import Mathlib.Tactic.LinearCombination
@[expose] public section
noncomputable section
namespace QP
open Matrix Finset
open scoped ComplexOrder
variable {n : ℕ}

def rank (v : Fin n → ℂ) : Sq n := vecMulVec v (star v)
def norm2 (v : Fin n → ℂ) := star v ⬝ᵥ v

theorem rank_mul (v w : Fin n → ℂ) :
    rank v * rank w = (star v ⬝ᵥ w) • vecMulVec v (star w) := by
  unfold rank
  rw [vecMulVec_mul_vecMulVec]
  ext i j
  simp [vecMulVec_apply,mul_left_comm]

theorem complement (v w : Fin n → ℂ) (hv : v ≠ 0) (he : norm2 w = norm2 v)
    (ho : star v ⬝ᵥ w = 0) :
    (norm2 v • (1 : Sq n) - rank v - rank w).PosSemidef := by
  let t := norm2 v
  have ht : 0 < t := dotProduct_star_self_pos_iff.mpr hv
  have hs : star t = t := by unfold t norm2; rw [←star_dotProduct]
  have vo : star w ⬝ᵥ v = 0 := by rw [star_dotProduct,ho,star_zero]
  have a : rank v * rank v = t • rank v := rank_mul v v
  have b : rank w * rank w = t • rank w := by
    rw [rank_mul,show star w ⬝ᵥ w = t from he]; rfl
  have c : rank v * rank w = 0 := by rw [rank_mul,ho,zero_smul]
  have d : rank w * rank v = 0 := by rw [rank_mul,vo,zero_smul]
  let M := t • (1 : Sq n) - rank v - rank w
  have hr : Mᴴ = M := by
    simp [M,rank,conjTranspose_vecMulVec,hs]
  have hm : Mᴴ * M = t • M := by
    rw [hr]
    unfold M
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one,a,b,c,d,smul_sub]
    abel
  have h := (posSemidef_conjTranspose_mul_self M).smul (inv_nonneg.mpr ht.le)
  rw [hm,inv_smul_smul₀ ht.ne'] at h
  exact h

def bh (J : Sq n) : Sq n →ₗ[ℂ] Sq n where
  toFun A := A.trace • (1 : Sq n) - A - J * Aᵀ * Jᴴ
  map_add' A B := by simp [add_smul,Matrix.mul_add,Matrix.add_mul]; abel
  map_smul' c A := by simp [smul_sub,smul_smul]

def structureJ (J : Sq n) : Prop := Jᵀ = -J ∧ Jᴴ * J = 1

theorem bh_rank {J : Sq n} (hj : structureJ J) (v : Fin n → ℂ) :
    (bh J (rank v)).PosSemidef := by
  by_cases hv : v = 0
  · simp [hv,rank,PosSemidef.zero]
  let w := J *ᵥ star v
  have ho : star v ⬝ᵥ w = 0 := by
    have e : star v ⬝ᵥ w = -(star v ⬝ᵥ w) := by
      unfold w
      conv_lhs => rw [dotProduct_mulVec,←mulVec_transpose,hj.1,neg_mulVec,neg_dotProduct,
        dotProduct_comm]
    linear_combination (norm := ring) (1/2 : ℂ)*e
  have he : norm2 w = norm2 v := by
    unfold norm2 w
    rw [star_mulVec,star_star,←dotProduct_mulVec,mulVec_mulVec,hj.2,one_mulVec,dotProduct_comm]
  have hw : J * (rank v)ᵀ * Jᴴ = rank w := by
    have h : (rank v)ᵀ = vecMulVec (star v) v := by
      ext i j; simp [rank,vecMulVec_apply,mul_comm]
    rw [h,mul_vecMulVec,vecMulVec_mul]
    simp [rank,w,star_mulVec]
  change (trace (rank v) • (1 : Sq n) - rank v - J * (rank v)ᵀ * Jᴴ).PosSemidef
  rw [hw,show trace (rank v) = norm2 v by rw [rank,trace_vecMulVec,dotProduct_comm]; rfl]
  exact complement v w hv he ho

theorem bh_positive {J : Sq n} (hj : structureJ J) {A : Sq n} (h : A.PosSemidef) :
    (bh J A).PosSemidef := by
  let U : Sq n := h.isHermitian.eigenvectorUnitary
  let a := h.isHermitian.eigenvalues
  have hd : A = U * diagonal (fun i => (a i : ℂ)) * Uᴴ := by
    simpa [U,a,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def]
      using h.isHermitian.spectral_theorem
  have hr : A = ∑ i, (a i : ℂ) • rank (U.col i) := by
    conv_lhs => rw [hd]
    ext i j
    rw [Matrix.mul_apply,Matrix.sum_apply]
    apply sum_congr rfl
    intro k _
    simp [Matrix.mul_diagonal,rank,vecMulVec_apply]
    ring
  rw [hr,map_sum]
  apply posSemidef_sum
  intro i _
  rw [map_smul]
  exact (bh_rank hj _).smul (show (0:ℂ) ≤ (a i:ℂ) by exact_mod_cast h.eigenvalues_nonneg i)

end QP
