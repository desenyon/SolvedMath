import Frontiers.Bridge
import Frontiers.SignedIntegral
/-! Remove one phase at every vertex by Haar invariance. -/
noncomputable section
namespace Ice
open Stars Real Finset MeasureTheory Torus
open scoped ComplexConjugate
variable {C V E : Type} [Fintype C] [Fintype V] [Fintype E]
  (G : Host V E)

omit [Fintype C] in
lemma wave_shift (s : ℝ) (x y : C → T) (a b : T) (c : C) :
    wave s (fun j => x j + a) (fun j => y j + b) c =
      wave s x y c * (unitZ a * if s = 1 then conj (unitZ b) else unitZ b) := by
  unfold wave;by_cases h : s = 1 <;> simp [h,unit_add] <;> ring

lemma edge_shift (s : ℝ) (x y : C → T) (a b : T) :
    edgeValue s (fun j => x j + a) (fun j => y j + b) = edgeValue s x y := by
  unfold edgeValue
  simp_rw [wave_shift,← sum_mul]
  split <;> simp [norm_div,norm_mul,unit_norm]

variable [DecidableEq C] (o : C)
def pad (y : V → {c : C // c ≠ o} → T) (i : V) (c : C) : T :=
  if h : c ≠ o then y i ⟨c,h⟩ else 0

scoped instance measurablePi {I : Type} [Fintype I] : MeasurableAdd (I → T) :=
  ⟨fun _ => (continuous_const.add continuous_id).measurable,
   fun _ => (continuous_id.add continuous_const).measurable⟩

lemma gauge_integral (σ : E → ℝ) :
    signedIntegral G C σ = ∫ y, integrandS G σ (pad o y) := by
  let slice (x : V → C → T) (i : V) (c : {c : C // c ≠ o}) := x i c - x i o
  apply haar_bridge (integrandS G σ) _ (pad o) slice (integrandS_cont G σ)
  · apply continuous_pi;intro i;apply continuous_pi;intro c
    unfold pad
    by_cases h : c ≠ o
    · simp only [dif_pos h]
      exact (continuous_apply _).comp (continuous_apply _)
    simp only [dif_neg h];exact continuous_const
  intro x y
  have e : x + pad o y = fun i c => pad o (y + slice x) i c + x i o := by
    funext i c;by_cases h : c ≠ o
    · simp [pad,h,slice];abel
    simp [not_ne_iff.mp h,pad]
  rw [e]
  exact prod_congr rfl fun _ _ => edge_shift _ _ _ _ _

variable [DecidableEq V]
/-- A signed integral formula with a free choice of the coordinate to set to zero. -/
theorem theorem_two (hq : 2 ≤ Fintype.card C) (hd : ∀ i, 0 < degree G i)
    (σ : E → ℝ) (hs : ∀ e, |σ e| = 1) :
    let q : ℝ := Fintype.card C
    (∫ y, integrandS G σ (pad o y)) ≤ exp (∑ i, ((q-1)*log (D G i) + cq q)/D G i) *
      ∏ i, ((q^(q/2) / (2*π)^((q-1)/2)) * D G i^(-(q-1)/2)) := by
  letI : LinearOrder C := LinearOrder.lift' (Fintype.equivFin C) (Fintype.equivFin C).injective
  have t : 2 ≤ (Fintype.card C:ℝ) := by exact_mod_cast hq
  have d (i : V) : 0 < D G i := by have := hd i;unfold D;positivity
  have a := signed_integral G C hq hd σ hs
  rw [gauge_integral G o,exp_sum] at a
  simp_rw [fun i => leading _ _ t (d i),prod_mul_distrib,← exp_sum] at a
  dsimp only;rw [prod_mul_distrib];exact a
end Ice
