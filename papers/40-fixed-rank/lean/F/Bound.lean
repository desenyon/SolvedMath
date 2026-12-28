module
public import F.Kernel
public import F.Log

@[expose] public section
noncomputable section
namespace Fixed
open Real Set MeasureTheory Finset
variable {ι κ : Type} [Fintype ι] [Fintype κ] {a : K ι}

omit [Fintype ι] in
theorem radius_scale (x : ι → κ → ℝ) (y : ι → ℝ) (i j : ι) {t : ℝ} (ht : 0 ≤ t) :
    radius (fun i => y i*t) (fun i k => x i k*t) i j = radius y x i j * t := by
  simp only [radius,sqdist,← sub_mul,mul_pow,← sum_mul,← add_mul]
  rw [sqrt_mul (by positivity),sqrt_sq ht]

theorem Test.integrated_bound (ha : Test a) {l : ℕ} (hk : Fintype.card κ = 2*l)
    {y : ι → ℝ} (hy : ∀ i, 0 < y i) (x : ι → κ → ℝ) :
    val a (fun i j => log (radius y x i j / y i) + shift l +
      (log (radius y x i j / y j) + shift l)) ≤ 0 := by
  let L := fun (t : ℝ) i j =>
    t⁻¹ * (mass (2*l) (y i*t) - exp (-(2*(radius y x i j*t)))) +
    t⁻¹ * (mass (2*l) (y j*t) - exp (-(2*(radius y x i j*t))))
  apply ha.integrate (μ := volume.restrict (Ioi 0)) L
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    have hh := ha.mass_ineq hk (fun i => y i*t) (fun i k => x i k*t)
    simp only [radius_scale x y _ _ ht.le] at hh
    have he : L t = fun i j => t⁻¹ * (mass (2*l) (y i*t) + mass (2*l) (y j*t) -
        2 * exp (-(2 * (radius y x i j*t)))) := by
      funext i j; unfold L; ring
    rw [he,val_scale]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hh
  intro i j _
  have hr : 0 < radius y x i j := by
    have := hy i
    unfold radius sqdist; positivity
  have hi := mass_log l (hy i) hr
  have hj := mass_log l (hy j) hr
  unfold L
  exact ⟨hi.1.add hj.1,by rw [integral_add hi.1 hj.1,hi.2,hj.2]⟩

def cost (l : ℕ) : ℝ := log 2 + 2*shift l

theorem Test.bound (ha : Test a) (hn : val a (fun _ _ => 1) = -1)
    {l : ℕ} (hk : Fintype.card κ = 2*l)
    {y : ι → ℝ} (hy : ∀ i, 0 < y i) (x : ι → κ → ℝ) (P : K ι)
    (hp : ∀ i j, 0 < P i j) (hd : ∀ i j, y i^2 + y j^2 + sqdist x i j = 2*P i j*y i*y j) :
    val a (fun i j => log (P i j)) ≤ cost l := by
  have he (i j : ι) : log (radius y x i j / y i) + shift l + (log (radius y x i j / y j) + shift l) =
      1 * log (P i j) + cost l * 1 := by
    have hi := hy i
    have hj := hy j
    have hu := hp i j
    have hs : 0 < 2*P i j*y i*y j := by positivity
    unfold radius cost
    rw [hd,log_div (by positivity) hi.ne',log_div (by positivity) hj.ne',log_sqrt hs.le,
      log_mul (by positivity) hj.ne',log_mul (by positivity) hi.ne',log_mul (by norm_num) hu.ne']
    ring
  have h := ha.integrated_bound hk hy x
  rw [val_mixed a (fun i j => log (P i j)) (fun _ _ => 1) _ 1 (cost l)
    (fun i j _ => he i j),hn] at h
  linarith
