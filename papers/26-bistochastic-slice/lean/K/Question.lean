module
public import K.Parts
public import Mathlib.Analysis.Convex.Combination

@[expose] public section
noncomputable section
namespace Slice
open QP Matrix Finset
open scoped ComplexOrder
variable {n m : ℕ}

def compression (H : Map n) (U V : Rect n m) : Map m := (sand Uᴴ).comp (H.comp (sand V))

def admissible (n : ℕ) : Set (Map n) :=
  {H | bistochastic H ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ U V : Rect n k, Uᴴ * U = 1 → Vᴴ * V = 1 →
      0 ≤ gamma (coeff (compression H U V))}

def member (m : ℕ) (k : Fin 6) := complete m (scaled k)

theorem member_ok (hm : 3 ≤ m) (k : Fin 6) : member m k ∈ admissible (m+6) := by
  refine ⟨complete_bst (fits k) hm,?_⟩
  intro d _ _ U V _ _
  have h := complete_good (fits k) hm d Uᴴ Vᴴ
  rw [compMap,conjTranspose_conjTranspose] at h
  exact h

theorem isometry (m : ℕ) : (E m)ᴴ * E m = 1 := by
  ext i j
  simp [E,proj,mul_apply,one_apply,orig,(Fin.natAdd_injective 6 m).eq_iff,eq_comm]

theorem compress_E (H : Map (m+6)) : compression H (E m) (E m) = recover (m:=m) H := by
  rw [compression,E,conjTranspose_conjTranspose]; rfl

def weight (i : Fin 6) : ℝ := (bound i:ℝ) / 10

def avg (m : ℕ) := ∑ i, weight i • member m i

theorem compressed_avg (m : ℕ) :
    compression (avg m) (E m) (E m) = (10:ℂ)⁻¹ • raw := by
  rw [compress_E]
  have h : recover (m:=m) (avg m) = ∑ i, (weight i:ℂ) • recover (m:=m) (member m i) := by
    apply LinearMap.ext
    intro X
    simp only [avg,← Complex.coe_smul,recover,compMap,
      LinearMap.comp_apply,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  rw [h]
  rw [←part_sum,Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  rw [member,recover_complete,scaled,smul_smul]
  have he : (weight i:ℂ) * (bound i:ℂ)⁻¹ = (10:ℂ)⁻¹ := by
    simp only [weight,Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_ofNat]
    field_simp [(bound_pos i).ne']
  rw [he]

theorem negative_avg (m : ℕ) :
    gamma (coeff (compression (avg m) (E m) (E m))) < 0 := by
  rw [compressed_avg,gm_scale,raw_gamma]
  exact mul_neg_of_pos_of_neg (pow_pos (inv_pos.mpr (by norm_num)) _) (by norm_num)

theorem nonconvex (n : ℕ) (hn : 9 ≤ n) : ¬ Convex ℝ (admissible n) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 6 ≤ n by omega)
  have hm : 3 ≤ m := by omega
  intro hc
  have ha : avg m ∈ admissible (m+6) := by
    apply hc.sum_mem (w:=weight) (z:=member m) (t:=univ)
    · intro i _; unfold weight bound; split <;> norm_num
    · norm_num [Fin.sum_univ_succ,weight,bound]
    · intro i _; exact member_ok hm i
  exact (negative_avg m).not_ge (ha.2 6 (by decide) (by omega) (E m) (E m) (isometry m) (isometry m))
end Slice
