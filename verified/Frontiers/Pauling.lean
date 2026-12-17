import Frontiers.GraphEnergy
/-! Pauling’s estimate for Eulerian orientations, with an absolute numerical constant. -/
noncomputable section
namespace Ice
open Stars Real MeasureTheory Finset Torus Filter Topology
variable {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [CompactSpace X] [SecondCountableTopology X] [MeasureSpace X] [BorelSpace X]
  [Measure.IsAddHaarMeasure (volume : Measure X)] [IsProbabilityMeasure (volume : Measure X)]
variable {V E C : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype C]

theorem graph_integral (G : Host V E) (hd : ∀ i, 0 < degree G i)
    {L r B : ℝ} {U : C → X → ℂ} (hc : ∀ c, Continuous (U c))
    (siteB : SiteBound U L r B) (hr : 0 ≤ r) (hb : 0 ≤ B)
    (K : ℝ) (uk : ∀ y, ∑ c, ‖U c y‖^2 = K)
    (σ : V → V → ℝ) (sy : ∀ i j, σ i j = σ j i) (un : ∀ i j, |σ i j| = 1) :
    (∫ x : V → X, exp (-(∑ e, ∑ c, gap (σ (G.a e) (G.b e))
      (U c (x (G.a e))) (U c (x (G.b e))))/8)) ≤
    exp (∑ i, (K / D G i / 8 + target L r B (D G i))) := by
  have z := eliminate (graph_funded G hd) hc siteB hr hb (twist G σ) (graph_pair G σ sy un)
  simp_rw [density,graph_energy G U K uk σ sy un,neg_add,add_div,Real.exp_add] at z
  rw [integral_const_mul,neg_div,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at z
  rw [sum_add_distrib,← sum_div,Real.exp_add]
  exact z

def binaryL := log (2/π) / 2
lemma log_gaussian {d : ℝ} (p : 0 < d) :
    log (gaussian d) = binaryL - 1/2 * log d := by
  rw [gaussian,Real.log_sqrt (by positivity),div_mul_eq_div_div,
    log_div (by positivity) p.ne',binaryL]
  ring

lemma binary_site : SiteBound (fun _ : Unit => unitZ) binaryL 1 2048 := by
  intro p hp z
  have eq : exp (logCost binaryL 1 2048 p) = price p := by
    unfold logCost
    rw [← log_gaussian hp,exp_add,exp_log (by unfold gaussian;positivity)];rfl
  rw [eq]
  simpa [site,siteDensity,neg_mul] using one_site p hp (z ())

def binaryConstant : ℝ := 1 + 3*2048 + 1/8

theorem integral_binary (G : Host V E) (hd : ∀ i, 0 < degree G i) :
    IntegralBound G binaryConstant := by
  have b := graph_integral G hd (fun _ => unit_cont) binary_site
    (by norm_num) (by norm_num) 1 (by intro y;simp [unit_norm])
    (fun _ _ => 1) (by intros;rfl) (by intros;simp)
  simp only [gap_one,Fintype.sum_unique] at b
  have e (i) : 1 / D G i / 8 + target binaryL 1 2048 (D G i) =
      loss (D G i) binaryConstant + log (gaussian (D G i)) := by
    have dp : 0 < D G i := by unfold D;have := hd i;positivity
    rw [log_gaussian dp];unfold loss target binaryConstant;ring
  have g (i) : 0 < gaussian (D G i) := by
    have := hd i;unfold gaussian D;positivity
  simp_rw [e] at b
  rw [sum_add_distrib,exp_add,← Real.log_prod _ _ (fun i _ => (g i).ne'),
    exp_log (prod_pos fun i _ => g i)] at b
  have f : (∫ z : V → T, exp (-(∑ e, ‖unitZ (z (G.a e)) - unitZ (z (G.b e))‖^2 / 8))) =
      ∫ z : V → T, exp (-(∑ e, ‖unitZ (z (G.a e)) - unitZ (z (G.b e))‖^2) / 8) := by
    simp_rw [← sum_div,neg_div]
  exact (orientation_quadratic G).trans (f.le.trans b)

variable [DecidableEq E]
/-- The two finite entropy bounds. The constant is deliberately coarse. -/
theorem pauling [Nonempty V] (G : Host V E) (he : evenDegrees G) (hd : ∀ i, 0 < degree G i) :
    0 ≤ rho G - estimate G ∧
    rho G - estimate G ≤ (∑ v, loss (D G v) (binaryConstant+1/2)) / Fintype.card V ∧
    (∑ v, loss (D G v) (binaryConstant+1/2)) / Fintype.card V ≤ loss (H G) (binaryConstant+1/2) :=
  pauling_of_integral G he hd _ (integral_binary G hd)

/-- The convergence in Conjecture 2.2. Both vertex and edge types may vary. -/
theorem pauling_limit {W J : ℕ → Type} [∀ n, Fintype (W n)] [∀ n, Nonempty (W n)]
    [∀ n, DecidableEq (W n)] [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)]
    (A : ∀ n, Host (W n) (J n)) (he : ∀ n, evenDegrees (A n))
    (hd : ∀ n v, 0 < degree (A n) v)
    (hg : Tendsto (fun n => H (A n)) atTop atTop) :
    Tendsto (fun n => rho (A n) - estimate (A n)) atTop (𝓝 0) :=
  limit_of_integrals A he hd _ (fun n => integral_binary (A n) (hd n)) hg
end Ice
