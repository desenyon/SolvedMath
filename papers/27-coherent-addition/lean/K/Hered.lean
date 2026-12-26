module
public import K.Three
public import K.Two
public import K.Pure
@[expose] public section
noncomputable section
namespace Slice
open QP Matrix Finset
open scoped ComplexOrder
variable {k m n : ℕ} {H : Sq n →ₗ[ℂ] Sq n}

def Hered (G : Sq n →ₗ[ℂ] Sq n) : Prop :=
  ∀ m, ∀ U V : Rect m n, 0 ≤ gamma (coeff (compMap G U V))

theorem comp_comp (G : Sq n →ₗ[ℂ] Sq n) (U V : Rect m n) (S T : Rect k m) :
    compMap (compMap G U V) S T = compMap G (S * U) (T * V) := by
  apply LinearMap.ext
  intro X
  simp only [compMap,sand,LinearMap.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,
    conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem hereditary (h : Hered H) (U V : Rect m n) : Hered (compMap H U V) := by
  intro k S T
  rw [comp_comp]
  exact h _ _ _

theorem core_good : Hered core := by
  intro m U V
  by_cases h : 4 < m
  · rw [gm_excess _ _ _ h]
  interval_cases m
  · rw [gamma_zero]; norm_num
  · rw [gamma_step (n:=0)]
    simp [eps,gamma_zero]
    exact (pos_comp (H:=core) (fun _ ha => core_pos ha) U V _ (psingle 0)).diag_nonneg
  · exact two (pos_comp (H:=core) (fun _ ha => core_pos ha) U V)
  · exact good_three U V
  · rw [gm_comp,core_value]
    exact mul_nonneg (mul_star_self_nonneg _) (mul_nonneg (star_mul_self_nonneg _) (by norm_num))

theorem sand_valid (M : Sq m) : 0 ≤ gamma (coeff (sand M)) := by
  have h := gm_out M LinearMap.id
  rw [gm_id] at h
  change gamma (coeff (sand M)) = _ at h
  rw [h]
  exact mul_nonneg (mul_star_self_nonneg _) (by exact_mod_cast Nat.zero_le m.factorial)

theorem flipped_valid (M : Sq m) : 0 ≤ gamma (coeff (flipped M)) := by
  let A := bars M
  have e : coeff (flipped M) = fun a b i j => coeff (sand A) a b j i := by
    funext a b i j
    change (M * (single a b (1:ℂ))ᵀ * Mᴴ) i j = (A * single a b (1:ℂ) * Aᴴ) j i
    rw [transpose_single,sand_single,sand_single]
    simp [A,bars,mul_comm]
  rw [e,gm_swap]
  exact sand_valid _

theorem sand_good (M : Sq n) : Hered (sand M) := by
  intro m U V
  have e : compMap (sand M) U V = sand (U * M * Vᴴ) := by
    apply LinearMap.ext
    intro X
    simp only [compMap,sand,LinearMap.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,
      conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [e]
  exact sand_valid _

theorem flipped_good (M : Sq n) : Hered (flipped M) := by
  intro m U V
  have e : compMap (flipped M) U V = flipped (U * M * Vᵀ) := by
    apply LinearMap.ext
    intro X
    simp only [compMap,sand,flipped,LinearMap.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,
      conjTranspose_mul,conjTranspose_conjTranspose,transpose_mul,Matrix.mul_assoc]
    rfl
  rw [e]
  exact flipped_valid _
end Slice
