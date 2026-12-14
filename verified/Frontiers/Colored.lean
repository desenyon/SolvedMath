import Frontiers.Gauge
import Frontiers.Deficits
import Frontiers.Optimizer
/-! Prescribed incidences and the finite product bound for star avoidance. -/
noncomputable section
namespace Palette
open Ice Stars Real Finset MeasureTheory Torus
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (C : Type) [Fintype C] [DecidableEq C] (k : ℕ) (G : Host V E)

omit [DecidableEq V] [DecidableEq E] [DecidableEq C] in
lemma flatten : colorIntegral G C = signedIntegral G C (fun _ => -1) := by
  symm
  let f (y : V × C → T) := ∏ e, ‖colorKernel G y e‖
  let P (y : V × C → T) (i : V) (c : C) := y (i,c)
  let R (x : V → C → T) (p : V × C) := x p.1 p.2
  apply haar_bridge (integrandS G (fun _ => -1)) f P R (integrandS_cont G _)
  · exact continuous_pi fun i => continuous_pi fun c => continuous_apply (i,c)
  intro x y
  norm_num [integrandS,edgeValue,wave,f,colorKernel,P,R,add_comm]

omit [DecidableEq E] [DecidableEq C] in
lemma color_bound_aux [LinearOrder C] (hq : 2 ≤ Fintype.card C)
    (hd : ∀ i, 0 < degree G i) :
    colorIntegral G C ≤ exp (∑ i, siteLog (Fintype.card C) (D G i)) := by
  rw [flatten]
  exact signed_integral G C hq hd _ (fun _ => by simp)

omit [DecidableEq E] [DecidableEq C] in
theorem color_bound (hq : 2 ≤ Fintype.card C) (hd : ∀ i, 0 < degree G i) :
    colorIntegral G C ≤ exp (∑ i, siteLog (Fintype.card C) (D G i)) := by
  letI : LinearOrder C := LinearOrder.lift' (Fintype.equivFin C) (Fintype.equivFin C).injective
  exact color_bound_aux C G hq hd

theorem prescribed (hq : 2 ≤ Fintype.card C) (hd : ∀ i, 0 < degree G i)
    (t : V × C → ℕ) :
    ((fiber G t).card : ℝ)/(Fintype.card C : ℝ)^Fintype.card E ≤
      exp (∑ i, siteLog (Fintype.card C) (D G i)) := by
  haveI : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  exact (profile_integral G t).trans (color_bound C G hq hd)

def localBound (q Q d : ℕ) := (√(q:ℝ))^Q * term q (Q-d) * exp (siteLog q d)

omit [DecidableEq E] [DecidableEq C] in
lemma roots : (∏ i, (√(Fintype.card C:ℝ))^degree G i) =
    (Fintype.card C : ℝ)^Fintype.card E := by
  unfold degree;rw [prod_pow_eq_pow_sum,Four.hand,card_univ,pow_mul,Real.sq_sqrt (by positivity)]

theorem finite_upper (hq : 2 ≤ Fintype.card C) (hd : ∀ i, 0 < degree G i) :
    (count C k G : ℝ) ≤ ∏ i, localBound (Fintype.card C) (k * Fintype.card C) (degree G i) := by
  haveI : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  by_cases h : count C k G = 0
  · rw [h,Nat.cast_zero]
    apply prod_nonneg;intro i _
    have := term_pos hq (k*Fintype.card C-degree G i)
    unfold localBound;positivity
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero h : 0 < count C k G)
  have a (i) : localBound (Fintype.card C) (k * Fintype.card C) (degree G i) =
      (ways C k G i:ℝ) * (exp (siteLog (Fintype.card C) (D G i)) *
        (√(Fintype.card C:ℝ))^degree G i) := by
    have e := degree_cap C k G x (mem_filter.mp hx).2 i
    have p : 0 < √(Fintype.card C:ℝ) := by positivity
    unfold localBound term ways slack D degree
    conv_lhs => lhs;lhs;rw [← Nat.sub_add_cancel e,pow_add]
    field_simp;ring
  simp_rw [a,prod_mul_distrib,roots,← exp_sum]
  exact (count_integral C k G).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (color_bound C G hq hd) (by positivity)) (by positivity))
end Palette
