module
public import K.Pieces
@[expose] public section
noncomputable section
namespace Slice
open QP Matrix Finset
open scoped ComplexOrder

theorem part_entry (k a b i j : Fin 6) :
    coeff (piece k) a b i j = (item k a b i j:ℂ) := by
  rw [←tab,piece,formula]
  split
  · change (cm K * single a b (1:ℂ) * (cm K)ᴴ) i j = _
    rw [sand_single]; simp
  split
  · change (cm L * (single a b (1:ℂ))ᵀ * (cm L)ᴴ) i j = _
    rw [transpose_single,sand_single]; simp
  exact block_entry _ _ _ _ _ _ _

theorem part_sum : ∑ k, piece k = raw := by
  apply coeff_ext
  intro a b i j
  rw [raw_entries,←tab_sum,total_cast]
  change (∑ k, piece k) (single a b 1) i j = _
  rw [LinearMap.sum_apply,Matrix.sum_apply]
  exact sum_congr rfl fun k _ => part_entry k a b i j

theorem part_pos (k : Fin 6) : Positive (piece k) := by
  intro X hx
  rw [piece]
  split
  · exact hx.mul_mul_conjTranspose_same _
  split
  · exact hx.transpose.mul_mul_conjTranspose_same _
  exact block_psd _ _ j4_ok hx

theorem part_good (k : Fin 6) : Hered (piece k) := by
  rw [piece]
  split
  · exact sand_good _
  split
  · exact flipped_good _
  have e : block (left k) J4 (right k) = compMap core (cm (left k)) (cm (right k))ᴴ := by
    apply LinearMap.ext
    intro X
    have em : cm (1:Z 4 4) = 1 := by ext; simp [one_apply]
    simp only [core,block,compMap,em,sand,LinearMap.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,
      Matrix.one_mul,Matrix.mul_one,conjTranspose_one,conjTranspose_conjTranspose]
  rw [e]
  exact hereditary core_good _ _

def scaled (k : Fin 6) : Map 6 := (bound k:ℂ)⁻¹ • piece k

theorem scaled_entry (k a b i j : Fin 6) :
    coeff (scaled k) a b i j = (bound k:ℂ)⁻¹ * (item k a b i j:ℂ) := by
  rw [←part_entry]; rfl

theorem bound_pos (k : Fin 6) : 0 < (bound k:ℂ) := by
  unfold bound
  split <;> norm_num

theorem ratio {z : ℤ} {k : Fin 6} (h : z ≤ bound k) :
    0 ≤ 1 - (bound k:ℂ)⁻¹ * z := by
  apply sub_nonneg.mpr
  rw [inv_mul_le_iff₀ (bound_pos k),mul_one]
  exact_mod_cast h

theorem cost (k : Fin 6) : (∑ i, row (scaled k) i) ≤ 3 := by
  simp only [row,scaled_entry,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,mul_one,← mul_sum,←total_cast]
  have h : (3:ℂ) ≤ (bound k:ℂ)⁻¹ *
      (total (fun i => total (fun a => item k a a i i)) : ℂ) := by
    rw [le_inv_mul_iff₀ (bound_pos k),mul_comm]
    exact_mod_cast tab_min k
  exact (sub_le_sub_left h 6).trans (by norm_num)

theorem fits (k : Fin 6) : Fits (scaled k) := by
  constructor
  · intro X hx
    exact (part_pos k _ hx).smul (inv_nonneg.mpr (bound_pos k).le)
  · exact scale_good (part_good k) (inv_nonneg.mpr (bound_pos k).le)
  · intro i j hij
    simp only [scaled_entry,←mul_sum,←total_cast,(tab_row k i j).1 hij,Int.cast_zero,mul_zero]
  · intro a b hab
    simp only [scaled_entry,←mul_sum,←total_cast,(tab_col k a b).1 hab,Int.cast_zero,mul_zero]
  · intro i
    simp only [row,scaled_entry,←mul_sum,←total_cast]
    exact ratio (tab_row k i i).2
  · exact cost k
  · intro a
    simp only [Slice.col,scaled_entry,←mul_sum,←total_cast]
    exact ratio (tab_col k a a).2
end Slice
