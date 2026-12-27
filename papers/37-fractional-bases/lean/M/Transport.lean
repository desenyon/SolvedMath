module
public import M.Moments

@[expose] public section
noncomputable section
namespace Modulus
open Real MeasureTheory Finset
open scoped ComplexConjugate
variable {D K : Type} [Fintype D]

def Suitable (F : (D → ℂ) → ℝ) :=
  Moments F ∧ ∀ v z : D → ℂ, Supported (fun t => F (shuttle v (z,t)).1)

theorem Suitable.one : Suitable (D:=D) (fun _ => 1) := by
  refine ⟨Moments.const _, fun _ _ => ?_⟩
  exact ⟨continuous_const,1,one_pos,fun _ => ⟨fun _ => 1,differentiable_const _,norm_one,
    fun _ _ => norm_one.le⟩⟩

theorem Suitable.mul {F G : (D → ℂ) → ℝ} (h : Suitable F) (k : Suitable G) :
    Suitable (fun z => F z * G z) :=
  ⟨h.1.mul k.1,fun v z => (h.2 v z).mul (k.2 v z)⟩

theorem Suitable.prod (s : Finset K) (F : K → (D → ℂ) → ℝ)
    (h : ∀ i ∈ s, Suitable (F i)) : Suitable (fun z => ∏ i ∈ s, F i z) :=
  ⟨Moments.prod s F (fun i hi => (h i hi).1),fun v z =>
    supported_prod s (fun i t => F i (shuttle v (z,t)).1) (fun i hi => (h i hi).2 v z)⟩

theorem shuttle_affine (u v z : D → ℂ) (t : ℂ) :
    observe u (shuttle v (z,t)).1 = observe u z +
      (∑ d, u d * conj (v d)) * (t-observe v z) := by
  simp only [observe,shuttle,mul_add,←mul_assoc,sum_add_distrib,←sum_mul]

theorem Suitable.sq (u : D → ℂ) : Suitable (fun z => ‖observe u z‖^2) := by
  refine ⟨(Moments.observe u).square,fun v z => ?_⟩
  simp only [shuttle_affine]
  apply supported_square
  fun_prop

theorem Suitable.warp {x : ℝ} (hx : 0 < x) (u : D → ℂ) :
    Suitable (fun z => Modulus.warp x (‖observe u z‖^2)) := by
  refine ⟨Moments.warped hx (Moments.observe u),fun v z => ?_⟩
  simp only [shuttle_affine]
  refine supported_warp hx _ (by fun_prop) ‖∑ d, u d * conj (v d)‖ ?_
  intro a b
  rw [add_sub_add_left_eq_sub,←mul_sub,sub_sub_sub_cancel_right,norm_mul,dist_eq_norm]

theorem single_change {v : D → ℂ} (hv : normalized v) {x : ℝ} (hx : 0 < x)
    {F : (D → ℂ) → ℝ} (hF : Suitable F) :
    (∫ z, warp x (‖observe v z‖^2) * F z ∂cloud D) ≤
      ∫ z, ‖observe v z‖^2 * F z ∂cloud D := by
  have h₁ := shuttle_int hv ((Suitable.warp hx v).mul hF).1.int
  have h₂ := shuttle_int hv ((Suitable.sq v).mul hF).1.int
  rw [← shuttle_integral hv,← shuttle_integral hv (fun z => ‖observe v z‖^2 * F z),
    integral_prod _ h₁,integral_prod _ h₂]
  apply integral_mono_ae h₁.integral_prod_left h₂.integral_prod_left
  filter_upwards [h₁.prod_right_ae,h₂.prod_right_ae] with z hw hs
  simp only [observe_shuttle hv] at hw hs ⊢
  exact circular_replace hx (hF.2 v z) hs hw

theorem product_change (V : K → D → ℂ) (x : K → ℝ) (hv : ∀ i, normalized (V i))
    (hx : ∀ i, 0 < x i) (s : Finset K) {F : (D → ℂ) → ℝ} (hF : Suitable F) :
    (∫ z, (∏ i ∈ s, warp (x i) (‖observe (V i) z‖^2)) * F z ∂cloud D) ≤
      ∫ z, (∏ i ∈ s, ‖observe (V i) z‖^2) * F z ∂cloud D := by
  classical
  induction s using Finset.induction_on generalizing F with
  | empty => simp
  | @insert i s hi ih =>
    simp only [prod_insert hi,mul_assoc]
    apply le_trans (single_change (hv i) (hx i) ((Suitable.prod s
      (fun j z => warp (x j) (‖observe (V j) z‖^2)) (fun j _ => Suitable.warp (hx j) (V j))).mul hF))
    simp only [mul_left_comm (‖observe (V i) _‖^2)]
    exact ih ((Suitable.sq (V i)).mul hF)

def warpedProduct [Fintype K] (V : K → D → ℂ) (x : K → ℝ) (z : D → ℂ) :=
  ∏ i, warp (x i) (‖observe (V i) z‖^2)

theorem transport [Fintype K] (V : K → D → ℂ) (x : K → ℝ) (hv : ∀ i, normalized (V i))
    (hx : ∀ i, 0 < x i) :
    (∫ z, warpedProduct V x z ∂cloud D) ≤ ∫ z, ∏ i, ‖observe (V i) z‖^2 ∂cloud D := by
  simpa [warpedProduct] using product_change V x hv hx univ Suitable.one

end Modulus
