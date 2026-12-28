module
public import F.Euclid
public import F.Blur

@[expose] public section
noncomputable section
namespace Fixed
open Real Set MeasureTheory Finset
variable {ι κ : Type} [Fintype ι] [Fintype κ] {a : K ι}

theorem Test.integrate (ha : Test a) {μ : Measure ℝ} {D : K ι}
    (L : ℝ → K ι) (hl : ∀ᵐ x ∂μ, val a (L x) ≤ 0)
    (h : ∀ i j, i ≠ j → Integrable (fun x => L x i j) μ ∧ (∫ x, L x i j ∂μ) = D i j) :
    val a D ≤ 0 := by
  have hi (i j : ι) : Integrable (fun x => a i j * L x i j) μ := by
    by_cases he : i=j
    · subst j; simp [ha.diag]
    exact (h i j he).1.const_mul _
  have ht : (∫ x, val a (L x) ∂μ) ≤ 0 := integral_nonpos_of_ae hl
  unfold val at *
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))] at ht
  apply le_of_eq_of_le _ ht
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  by_cases he : i=j
  · subst j; simp [ha.diag]
  rw [(h i j he).2]

theorem val_scale (a D : K ι) (x : ℝ) : val a (fun i j => x * D i j) = x * val a D := by
  simp only [val,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem Test.average (ha : Test a) {H : K ι} (F : ℝ → K ι) (hg : ∀ y, Good a (F y))
    (he : ∀ i j, i ≠ j → (∫ y, normal y * F y i j) = H i j)
    (hp : ∀ i j, i ≠ j → 0 < H i j) : Good a H := by
  intro w hw
  refine ha.integrate (μ := volume)
    (fun y i j => normal y * edge w (F y) i j) (.of_forall fun y => ?_) ?_
  · rw [val_scale]
    exact mul_nonpos_of_nonneg_of_nonpos (normal_pos _).le (hg y w hw)
  intro i j hij
  have hi : Integrable (fun y => normal y * F y i j) := by
    by_contra h
    have hz := he i j hij
    rw [integral_undef h] at hz
    exact (hp i j hij).ne hz
  have ht (y : ℝ) : normal y * edge w (F y) i j =
      normal y * (w i + w j) - (2*w i*w j) * (normal y * F y i j) := by
    unfold edge; ring
  simp_rw [ht]
  have hl := normal_int.mul_const (w i+w j)
  have hr := hi.const_mul (2*w i*w j)
  exact ⟨hl.sub hr,by rw [integral_sub hl hr,integral_mul_const,integral_const_mul,
    normal_total,one_mul,he i j hij]; rfl⟩

theorem mix_pos {b : κ → ℝ} (hb : ∀ l, 0 ≤ b l) (x : κ → ℝ) : 0 < mix b x := by
  have hi : IntegrableOn (fun w => g 0 w * block w b x) (Ioi 0) :=
    g_weight 0 (by unfold block J; fun_prop) fun w hw => block_range hw hb x
  have hp (w : ℝ) (hw : 0 < w) : 0 < g 0 w * block w b x := by
    rw [g_zero]
    refine mul_pos (by positivity) (prod_pos fun k _ => ?_)
    have hx := hb k
    unfold J; positivity
  unfold mix
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hi]
  · have he : Ioi (0:ℝ) ⊆ Function.support (fun w => g 0 w * block w b x) :=
      fun w hw => (hp _ hw).ne'
    rw [inter_eq_self_of_subset_right he]
    exact isOpen_Ioi.measure_pos volume Set.nonempty_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    exact (hp _ hw).le

theorem mix_const (b : ℝ) (x : κ → ℝ) :
    mix (fun _ => b) x = ∫ w in Ioi 0, g 0 w * ((√w / √(w+b))^Fintype.card κ *
      exp (-((∑ k, x k ^ 2)/(w+b)))) := by
  unfold mix block J
  simp only [Finset.prod_mul_distrib,prod_const,card_univ,← Real.exp_sum,sum_neg_distrib,sum_div]

theorem mix_zero (x : κ → ℝ) : mix (fun _ => 0) x = exp (-(2 * √(∑ k, x k ^ 2))) := by
  rw [mix_const,← g_laplace (sum_nonneg fun _ _ => sq_nonneg _)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro w hw
  change 0 < w at hw
  simp [div_self (sqrt_pos.mpr hw).ne']
