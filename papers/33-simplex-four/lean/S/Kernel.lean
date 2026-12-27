module
public import S.Bounds
@[expose] public section
noncomputable section
namespace Four
open Real Set
open scoped ComplexConjugate

theorem ave_root {A S U V : ℂ} (hs : 4*U*V = A^2-S^2)
    (hu : ‖U‖ < ‖(A+S)/2‖) (hv : ‖V‖ < ‖(A+S)/2‖) :
    ave (fun x => (A-U*ang x-V*conj (ang x))⁻¹) = S⁻¹ := by
  let L := (A+S)/2
  have hn : 0 < ‖L‖ := lt_of_le_of_lt (norm_nonneg _) hu
  have hl := norm_pos_iff.mp hn
  have ha : ‖U/L‖ < 1 := by rw [norm_div,div_lt_one hn]; exact hu
  have hb : ‖V/L‖ < 1 := by rw [norm_div,div_lt_one hn]; exact hv
  have he : L^2-A*L+U*V = 0 := by unfold L; linear_combination hs/4
  have e (x : ℝ) : (A-U*ang x-V*conj (ang x))⁻¹ =
      L⁻¹ * ((1-U/L*ang x)⁻¹*(1-V/L*conj (ang x))⁻¹) := by
    rw [←mul_inv,←mul_inv]
    congr 1
    field_simp
    linear_combination -he - U*V*ang_mul x
  simp_rw [e]
  rw [ave_mul,geo_double ha hb,←mul_inv]
  congr 1
  field_simp
  unfold L
  linear_combination -hs/4

def small (u : ℝ) := u ∈ Icc (0:ℝ) (1/100)
def disc (r p u : ℝ) := 1-2*u*lin r p+r^2*u^2
def ker (r p u : ℝ) := (√(disc r p u))⁻¹

theorem disc_pos {u r p : ℝ} (hu : small u) (hr : r ∈ Icc (0:ℝ) 1)
    (hp : p ∈ Icc (0:ℝ) 1) : 0 < disc r p u := by
  unfold disc
  nlinarith [mul_le_of_le_one_right hu.1 (le_of_abs_le (lin_bound hr hp)),hu.2,sq_nonneg (r*u)]

theorem ave_ker (x y : ℝ) {u : ℝ} (hu : small u) :
    ave (fun t => (1-(u:ℂ)*core x y t)⁻¹) = (ker (high x) (high y) u:ℂ) := by
  let r := high x
  let p := high y
  let A := 1-u*lin r p
  let S := √(disc r p u)
  have hs : S^2 = disc r p u := sq_sqrt (disc_pos hu (high_mem x) (high_mem y)).le
  have ha : 1/2 < A := by
    unfold A
    linarith [mul_le_of_le_one_right hu.1 (le_of_abs_le (lin_bound (high_mem x) (high_mem y))),hu.2]
  have hn (W : ℂ) (hw : ‖W‖ ≤ 4) : ‖(u:ℂ)*W‖ < ‖((A:ℂ)+S)/2‖ := by
    have hsp : 0 ≤ S := sqrt_nonneg _
    rw [norm_mul,Complex.norm_of_nonneg hu.1,norm_div,←Complex.ofReal_add,
        Complex.norm_of_nonneg (by linarith : 0 ≤ A+S), Complex.norm_ofNat]
    nlinarith [hu.2,mul_le_mul_of_nonneg_left hw hu.1]
  have he : 4*((u:ℂ)*plus x y)*(u*minus x y) = (A:ℂ)^2-(S:ℂ)^2 := by
    rw [show 4*((u:ℂ)*plus x y)*(u*minus x y) =
      (u:ℂ)^2*(4*plus x y*minus x y) by ring, relation]
    norm_cast
    rw [hs]
    unfold A disc r p
    ring
  have h := ave_root he (hn _ (coeffs_bound x y).1) (hn _ (coeffs_bound x y).2)
  rw [ker,Complex.ofReal_inv,←show ave _ = (S:ℂ)⁻¹ from h]
  congr 1
  funext t
  unfold core A r p
  push_cast
  ring_nf
end Four
