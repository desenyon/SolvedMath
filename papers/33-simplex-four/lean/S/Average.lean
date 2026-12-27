module
public import S.Product

@[expose] public section
noncomputable section
namespace Four
open Real MeasureTheory Filter
open scoped ComplexConjugate
@[simp] theorem norm_ang (x : ℝ) : ‖ang x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem ave_bound {f : ℝ → ℂ} {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C) : ‖ave f‖ ≤ C := by
  have hp : 0 < 2*π := by positivity
  rw [ave,norm_div,norm_mul,Complex.norm_of_nonneg pi_pos.le,Complex.norm_ofNat,
    div_le_iff₀ hp]
  simpa [abs_of_pos hp] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=2*π)
      (f:=f) (fun x _ => h x))

theorem ave_ct {X : Type} [TopologicalSpace X] (f : X → ℝ → ℂ)
    (h : Continuous (Function.uncurry f)) : Continuous fun x => ave (f x) :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ:=volume) (a₀:=0) h (continuous_const (y:=2*π))).div_const _

theorem ave_series {f : ℕ → ℝ → ℂ} {g : ℝ → ℂ} {B : ℕ → ℝ}
    (hf : ∀ k, Continuous (f k)) (hb : Summable B) (h : ∀ k x, ‖f k x‖ ≤ B k)
    (hg : ∀ x, HasSum (fun k => f k x) (g x)) : HasSum (fun k => ave (f k)) (ave g) := by
  simp only [ave,intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*π)]
  exact (hasSum_integral_of_dominated_convergence (F:=f) (f:=g) (fun k _ => B k)
    (fun k => (hf k).aestronglyMeasurable) (fun k => Eventually.of_forall (h k))
    (Eventually.of_forall fun _ => hb) (integrable_const _)
    (Eventually.of_forall hg)).div_const _

theorem geo_inner (a b : ℂ) (hb : ‖b‖ < 1) (i : ℕ) :
    ave (fun x => (a*ang x)^i*(1-b*conj (ang x))⁻¹) = (a*b)^i := by
  let f := fun (j : ℕ) x => (a*ang x)^i*(b*conj (ang x))^j
  have h := ave_series (f:=f) (g:=fun x => (a*ang x)^i*(1-b*conj (ang x))⁻¹)
    (fun j => by unfold f;fun_prop)
    ((summable_geometric_of_lt_one (norm_nonneg b) hb).mul_left (‖a‖^i))
    (by intros;simp [f,norm_pow])
    (fun x => (hasSum_geometric_of_norm_lt_one
      (by simpa [norm_mul] using hb : ‖b*conj (ang x)‖ < 1)).mul_left _)
  apply h.unique
  convert hasSum_ite_eq i ((a*b)^i) using 1
  funext j
  have e (x) : f j x = (a^i*b^j)*(ang x^i * conj (ang x)^j) := by unfold f;ring
  show ave (fun x => f j x) = _
  simp_rw [e]
  rw [ave_mul,ave_orth]
  by_cases hj : j=i
  · simp [hj,mul_pow]
  · simp [hj,Ne.symm hj]

theorem geo_double {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ave (fun x => (1-a*ang x)⁻¹*(1-b*conj (ang x))⁻¹) = (1-a*b)⁻¹ := by
  have hn (x : ℝ) : 1-‖b‖ ≤ ‖1-b*conj (ang x)‖ := by
    simpa [norm_mul] using norm_sub_norm_le (1:ℂ) (b*conj (ang x))
  let f := fun (i : ℕ) x => (a*ang x)^i*(1-b*conj (ang x))⁻¹
  have hf (i) : Continuous (f i) := by
    have hk (x) : 1-b*conj (ang x) ≠ 0 := norm_pos_iff.mp ((sub_pos.mpr hb).trans_le (hn x))
    unfold f
    fun_prop (disch:=exact hk _)
  have h := ave_series (f:=f) (g:=fun x => (1-a*ang x)⁻¹*(1-b*conj (ang x))⁻¹)
    hf ((summable_geometric_of_lt_one (norm_nonneg a) ha).mul_right (1-‖b‖)⁻¹)
    (fun i x => by
      simp only [f,norm_mul,norm_pow,norm_ang,mul_one,norm_inv]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [one_div] using one_div_le_one_div_of_le (sub_pos.mpr hb) (hn x))
    (fun x => (hasSum_geometric_of_norm_lt_one
      (by simpa [norm_mul] using ha : ‖a*ang x‖ < 1)).mul_right _)
  unfold f at h
  simp_rw [geo_inner a b hb] at h
  exact h.unique (hasSum_geometric_of_norm_lt_one (by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hb.le).trans_lt ha))
end Four
