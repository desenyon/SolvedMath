module
public import F.Envelope

@[expose] public section
noncomputable section
namespace Fixed
open MeasureTheory Real Set Finset
variable {ι κ : Type} [Fintype ι] [Fintype κ] {a : K ι}

def sqdist (x : ι → κ → ℝ) (i j : ι) := ∑ k, (x i k - x j k)^2
def radius (y : ι → ℝ) (x : ι → κ → ℝ) (i j : ι) := √(y i^2 + y j^2 + sqdist x i j)

def attenuated (y : ι → ℝ) (x : ι → κ → ℝ) (v : ℝ) (i j : ι) :=
  damp (y i) v * damp (y j) v * smoothed (fun i _ => y i^2/v) x i j

omit [Fintype ι] in
theorem integrated {k : ℕ} (hk : Fintype.card κ = k)
    (y : ι → ℝ) (x : ι → κ → ℝ) (i j : ι) :
    (∫ v in Ioi 0, g k v * attenuated y x v i j) = exp (-(2*radius y x i j)) := by
  cases k with
  | zero =>
    let : IsEmpty κ := Fintype.card_eq_zero_iff.mp hk
    simp only [attenuated,smoothed,mix,block,prod_of_isEmpty,mul_one,g_total,radius,sqdist,
      sum_of_isEmpty,add_zero,damp,← exp_add,← neg_add,← add_div]
    exact g_laplace (by positivity)
  | succ k =>
    unfold radius
    rw [← subordination k (by positivity) (by unfold sqdist; positivity)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro v _
    dsimp only [attenuated,damp,smoothed,sqdist]
    rw [← exp_add,← neg_add,← add_div,mix_const,hk]

theorem Test.mass_ineq (ha : Test a) {k : ℕ} (hk : Fintype.card κ = k)
    (y : ι → ℝ) (x : ι → κ → ℝ) :
    val a (fun i j => mass k (y i) + mass k (y j) - 2*exp (-(2*radius y x i j))) ≤ 0 := by
  let F := fun v i j => g k v * (damp (y i) v + damp (y j) v - 2*attenuated y x v i j)
  refine ha.integrate (μ := volume.restrict (Ioi 0)) F ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    change 0 < v at hv
    have hh := ha.all (b := fun i _ => y i^2/v) (fun i l => by positivity) x
      (fun i => damp (y i) v) (fun i => damp_range (y i) hv)
    have he (i j : ι) : F v i j =
        g k v * edge (fun i => damp (y i) v) (smoothed (fun i _ => y i^2/v) x) i j := by
      unfold F edge attenuated; ring
    simp_rw [show F v = _ from funext fun i => funext (he i),val_scale]
    exact mul_nonpos_of_nonneg_of_nonpos (g_nonneg _ _) hh
  intro i j _
  have hg (l : ι) := g_weight (f := damp (y l)) k (by unfold damp; fun_prop)
    (fun _ => damp_range _)
  have hi : IntegrableOn (fun v => g k v * attenuated y x v i j) (Ioi 0) := by
    by_contra hn
    have h := integrated hk y x i j
    rw [integral_undef hn] at h
    exact (exp_pos _).ne h
  have he (v : ℝ) : F v i j = g k v * damp (y i) v + g k v * damp (y j) v -
      2 * (g k v * attenuated y x v i j) := by unfold F; ring
  simp_rw [he]
  exact ⟨((hg i).add (hg j)).sub (hi.const_mul _),by
    rw [integral_sub,integral_add (hg i) (hg j),integral_const_mul,integrated hk]
    · rfl
    · exact (hg i).add (hg j)
    · exact hi.const_mul 2⟩
