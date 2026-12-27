module
public import M.Dilate
public import M.Variation

@[expose] public section
noncomputable section
namespace Modulus
open Real MeasureTheory Finset

variable {D K : Type} [Fintype D] [Fintype K]

theorem ratio_mean (l : D → ℝ) :
    Integrable (logRatio l) (cloud D) ∧
    (∫ z, logRatio l z ∂cloud D) = -(∑ d, cost (l d)) := by
  have hi (d : D) : Integrable (fun z : D → ℂ => ‖z d‖^2) (cloud D) :=
    (Moments.eval d).square.int
  have h (d : D) : Integrable (fun z : D → ℂ => log (1+l d) - l d * ‖z d‖^2) (cloud D) :=
    (integrable_const _).sub' ((hi d).const_mul _)
  refine ⟨integrable_finsetSum _ (fun d _ => h d),?_⟩
  unfold logRatio
  rw [integral_finsetSum univ (fun d _ => h d),←sum_neg_distrib]
  apply sum_congr rfl
  intro d _
  have e : (∫ z : D → ℂ, ‖z d‖^2 ∂cloud D) = 1 := by
    rw [cloud,integral_comp_eval (i:=d) (X:=fun _ : D => ℂ) (μ:=fun _ : D => circular) (f:=fun t : ℂ => ‖t‖^2)
      (circular_pow 2).aestronglyMeasurable]
    simpa using circular_even 1
  rw [integral_sub (integrable_const _) ((hi d).const_mul _),integral_const_mul,e,
    integral_const,probReal_univ,one_smul,cost]
  ring

theorem row_mean {v : D → ℂ} {x : ℝ} {l : D → ℝ} (hx : 0 < x) (hl : ∀ d, 0 ≤ l d)
    (hv : ∑ d, ‖v d‖^2 * (1+l d) = 1+x) :
    Integrable (fun z => log (warp x (‖observe v (dilate l z)‖^2))) (cloud D) ∧
    (∫ z, log (warp x (‖observe v (dilate l z)‖^2)) ∂cloud D) = phi x := by
  let w := fun d => v d * (√(1+l d) : ℂ)
  have hw : ∑ d, ‖w d‖^2 = 1+x := by
    rw [←hv]
    apply sum_congr rfl
    intro d _
    simp only [w,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,sq_sqrt
      (show 0 ≤ 1+l d by linarith [hl d])]
  have e (z : D → ℂ) : observe v (dilate l z) = observe w z := by
    simp only [observe,w,dilate_apply,Complex.real_smul,mul_assoc]
  obtain ⟨u,hu,he⟩ := normalize_row hx w hw
  simp only [e,he]
  exact average_logWarp hx hu

def tilted (V : K → D → ℂ) (x : K → ℝ) (l : D → ℝ) (z : D → ℂ) :=
  exp (logRatio l z) * warpedProduct V x (dilate l z)

variable {x : K → ℝ} {l : D → ℝ} {V : K → D → ℂ}

theorem warped_pos (hx : ∀ i, 0 < x i) (V : K → D → ℂ) (z : D → ℂ) :
    0 < warpedProduct V x z := prod_pos fun i _ => warp_pos (hx i) _

theorem tilted_mean (hx : ∀ i, 0 < x i) (hl : ∀ d, 0 ≤ l d)
    (hv : ∀ i, ∑ d, ‖V i d‖^2 * (1+l d) = 1+x i) :
    Integrable (fun z => log (tilted V x l z)) (cloud D) ∧
    (∫ z, log (tilted V x l z) ∂cloud D) = (∑ i, phi (x i)) - ∑ d, cost (l d) := by
  let F := fun i z => log (warp (x i) (‖observe (V i) (dilate l z)‖^2))
  have hi (i : K) : Integrable (F i) (cloud D) := (row_mean (hx i) hl (hv i)).1
  have hs := integrable_finsetSum univ (fun i _ => hi i)
  have he (z : D → ℂ) : log (tilted V x l z) = logRatio l z + ∑ i, F i z := by
    rw [tilted,log_mul (exp_pos _).ne' (warped_pos hx _ _).ne',log_exp,warpedProduct,
      log_prod (fun i _ => (warp_pos (hx i) _).ne')]
  simp only [he]
  refine ⟨(ratio_mean l).1.add hs,?_⟩
  rw [integral_add (ratio_mean l).1 hs,(ratio_mean l).2,integral_finsetSum univ (fun i _ => hi i),
    add_comm,←sub_eq_add_neg]
  congr 1
  exact sum_congr rfl (fun i _ => (row_mean (hx i) hl (hv i)).2)

theorem variation [DecidableEq K] [DecidableEq D] (hx : ∀ i, 0 < x i)
    (hl : ∀ d, 0 ≤ l d) (hu : ∀ i, normalized (V i))
    (hv : ∀ i, ∑ d, ‖V i d‖^2 * (1+l d) = 1+x i) :
    0 < (gram V).permanent.re ∧
    (∑ i, phi (x i)) - ∑ d, cost (l d) ≤ log (gram V).permanent.re := by
  have hi : Integrable (warpedProduct V x) (cloud D) :=
    (Moments.prod univ (fun i z => warp (x i) (‖observe (V i) z‖^2))
      (fun i _ => (Suitable.warp (hx i) (V i)).1)).int
  have hp : 0 < ∫ z, warpedProduct V x z ∂cloud D := by
    rw [integral_pos_iff_support_of_nonneg (fun z => (warped_pos hx V z).le) hi]
    simp [Function.support,(warped_pos hx V _).ne']
  have h := (transport V x hu hx).trans_eq (wick V)
  have he : (∫ z, warpedProduct V x z ∂cloud D) = ∫ z, tilted V x l z ∂cloud D :=
    tilt_change hl _
  have ht : Integrable (tilted V x l) (cloud D) := by
    by_contra hn
    rw [he,integral_undef hn] at hp
    exact lt_irrefl _ hp
  obtain ⟨hil,heq⟩ := tilted_mean hx hl hv
  refine ⟨hp.trans_le h,le_trans ?_ (log_le_log hp h)⟩
  rw [he,←heq]
  exact expect_log (fun z => mul_pos (exp_pos _) (warped_pos hx _ _)) ht hil

end Modulus
