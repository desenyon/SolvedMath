module
public import R.Layer

@[expose] public section
noncomputable section
namespace Ratios
open Finset
variable {ι : Type} [Fintype ι]

def splitForm (F G : Ker ι →ₗ[ℝ] ℝ) : ((Bool × ι × ι) → ℝ) →ₗ[ℝ] ℝ where
  toFun h := F (fun i j => h (false,i,j)) + G (fun i j => h (true,i,j))
  map_add' f g := by
    have he (b : Bool) : (fun i j => (f+g) (b,i,j)) =
        (fun i j => f (b,i,j)) + (fun i j => g (b,i,j)) := rfl
    rw [he, he, map_add, map_add]; ring
  map_smul' c f := by
    have he (b : Bool) : (fun i j => (c • f) (b,i,j)) =
        c • (fun i j => f (b,i,j)) := rfl
    rw [he, he, map_smul, map_smul, RingHom.id_apply, smul_add]

theorem layer_two (F G : Ker ι →ₗ[ℝ] ℝ) (x y : Ker ι)
    (hx : ∀ i j, 0 ≤ x i j) (hy : ∀ i j, 0 ≤ y i j)
    (h : ∀ t : ℝ, 0 < t → F (level x t) + G (level y t) ≤ 0) :
    F x + G y ≤ 0 := by
  let z := fun w : Bool × ι × ι => if w.1 then y w.2.1 w.2.2 else x w.2.1 w.2.2
  have hz : ∀ w, 0 ≤ z w := fun w => by unfold z; split; exact hy _ _; exact hx _ _
  exact layer_linear (splitForm F G) z hz h

theorem exists_cap (L : Ker ι →ₗ[ℝ] ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x t, L (level x t) ≤ B := by
  classical
  let g (f : ι → ι → Bool) := |L (fun i j => if f i j then 1 else 0)|
  refine ⟨∑ f, g f, sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  intro x t
  let f := fun i j => decide (t ≤ x i j)
  have he : L (level x t) ≤ g f := by simp [g,f]; exact le_abs_self _
  exact he.trans (single_le_sum (f := g) (fun _ _ => abs_nonneg _) (mem_univ f))

theorem quasi_bound (L : Ker ι →ₗ[ℝ] ℝ)
    (hL : ∀ f : ι → ℝ, Binary f → L (fun i j => f i*f j) ≤ 0)
    {B w : ℝ} (hb : 0 ≤ B) (hl : ∀ x t, L (level x t) ≤ B)
    (hw : 0 ≤ w) (z : Ker ι) (hz : ∀ i j, 0 ≤ z i j)
    (hs : ∀ i j, z i j = z j i)
    (hu : ∀ i j k, min (z i k) (z j k) ≤ z i j + w) :
    L z ≤ B * mass ι (fun _ _ => w) := by
  let y := fun i j => max (z i j - w) 0
  have hy (i j) : 0 ≤ y i j := le_max_right _ _
  have ha (t : ℝ) (ht : 0 < t) :
      L (level z t) ≤ B * (mass ι (level z t) - mass ι (level y t)) := by
    have hmon (i j) : level y t i j ≤ level z t i j := by
      have hle : y i j ≤ z i j := max_le (by linarith) (hz _ _)
      unfold level
      split <;> split <;> linarith
    by_cases he : ∀ i j, t ≤ z i j → t ≤ y i j
    · apply le_trans _ (mul_nonneg hb (sub_nonneg.mpr (mass_mono hmon)))
      apply level_sum _ _ hs _ _ hL
      intro i j k hi hj
      have h1 := he _ _ hi
      have h2 := he _ _ hj
      simp only [y, le_max_iff, not_le.mpr ht, or_false] at h1 h2
      have h3 : t+w ≤ min (z i k) (z j k) := le_min (by linarith) (by linarith)
      linarith [hu i j k]
    · push Not at he
      obtain ⟨i,j,h1,h2⟩ := he
      have he' := mass_gap hmon i j (by simp [level,h1,not_le.mpr h2])
      exact (hl _ _).trans (le_mul_of_one_le_right hb he')
  have H := layer_two (L - B • mass ι) (B • mass ι) z y hz hy (by
    intro t ht
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    linarith [ha t ht])
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at H
  have hm : mass ι z - mass ι y ≤ mass ι (fun _ _ => w) := by
    rw [← map_sub]
    exact mass_mono fun i j => sub_le_comm.mp (le_max_left _ _)
  linarith [mul_le_mul_of_nonneg_left hm hb]
