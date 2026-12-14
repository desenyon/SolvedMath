import Frontiers.MultiSite
import Stars.Isomorphism
set_option maxHeartbeats 600000
/-! Signed graph integrals, with vertices carrying a full set of phases.
The coefficient on log d is q - 1. -/
noncomputable section
namespace Ice
open Stars Real Finset MeasureTheory Torus
open scoped ComplexConjugate
variable {C V E : Type} [Fintype C] [Fintype V] [Fintype E]
  (G : Host V E)

def edgeValue (s : ℝ) (x y : C → T) :=
  ‖(∑ c, wave s x y c) / (Fintype.card C : ℂ)‖
def integrandS (σ : E → ℝ) (x : V → C → T) :=
  ∏ e, edgeValue (σ e) (x (G.a e)) (x (G.b e))
def signedIntegral (C : Type) [Fintype C] (σ : E → ℝ) :=
  ∫ x : V → C → T, integrandS G σ x

omit [Fintype V] [Fintype E] [Fintype C] in
lemma edge_cont (σ : E → ℝ) (e : E) (c : C) :
    Continuous (fun x : V → C → T => wave (σ e) (x (G.a e)) (x (G.b e)) c) := by
  have h (i : V) : Continuous (fun x : V → C → T => unitZ (x i c)) :=
    unit_cont.comp ((show Continuous (fun y : C → T => y c) from continuous_apply _).comp
      (show Continuous (fun x : V → C → T => x i) from continuous_apply _))
  unfold wave
  by_cases a : σ e = 1
  · simp only [a,if_true];exact (h _).mul (h _).star
  simp only [if_neg a];exact (h _).mul (h _)

omit [Fintype V] in
lemma integrandS_cont (σ : E → ℝ) : Continuous (integrandS (C:=C) G σ) :=
  continuous_finset_prod _ fun e _ =>
    ((continuous_finset_sum _ fun c _ => edge_cont G σ e c).div_const _).norm

variable [DecidableEq V]
omit [Fintype V] [Fintype E] [DecidableEq V] in
lemma lift_signs (σ : E → ℝ) (hs : ∀ e, |σ e| = 1) :
    ∃ s : V → V → ℝ, (∀ i j, s i j = s j i) ∧ (∀ i j, |s i j| = 1) ∧
      ∀ e, s (G.a e) (G.b e) = σ e := by
  classical
  let s (i j : V) := if h : ∃ e, G.links e i j then σ h.choose else 1
  have b (i j : V) (e : E) (he : G.links e i j) : s i j = σ e := by
    have a := (show ∃ f, G.links f i j from ⟨e,he⟩)
    rw [show s i j = σ a.choose by exact dif_pos a,G.links_unique a.choose_spec he]
  refine ⟨s,?_,?_,fun e => b _ _ e (Or.inl ⟨rfl,rfl⟩)⟩
  · intro i j
    by_cases h : ∃ e, G.links e i j
    · obtain ⟨e,he⟩ := h
      rw [b _ _ _ he,b _ _ e (Or.symm he)]
    have k : ¬ ∃ e, G.links e j i := by rintro ⟨e,a⟩;exact h ⟨e,Or.symm a⟩
    simp [s,h,k]
  intro i j;unfold s;split <;> simp [hs]

def cq (q : ℝ) := (q-1) + 3*multiB q + 1/2
def siteLog (q d : ℝ) := multiL q - (q-1)/2 * log d + ((q-1)*log d + cq q)/d

lemma radius_le [LinearOrder C] (hq : 2 ≤ (Fintype.card C : ℝ)) : radius C ≤ 4 := by
  have p : 0 < (Fintype.card C:ℝ) := by linarith
  refine (sum_le_sum (s:=univ) (g:=fun _ : C × C => weightC C ^ 2) ?_).trans ?_
  · intro a _;split <;> simp [sq_nonneg]
  rw [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,weightC]
  apply le_of_eq;field_simp;ring

theorem signed_integral (C : Type) [Fintype C] [LinearOrder C] (hq : 2 ≤ Fintype.card C)
    (hd : ∀ i, 0 < degree G i) (σ : E → ℝ) (hs : ∀ e, |σ e| = 1) :
    signedIntegral G C σ ≤ exp (∑ i, siteLog (Fintype.card C) (D G i)) := by
  haveI : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  have q : 2 ≤ (Fintype.card C:ℝ) := by exact_mod_cast hq
  obtain ⟨s,sy,un,e⟩ := lift_signs G σ hs
  have z := graph_integral G hd (feature_cont (C:=C)) (multi_site q)
    (by linarith) (multiB_nn q) (radius C) fixed_norm s sy un
  let f (x : V → C → T) (a : E) := wave (σ a) (x (G.a a)) (x (G.b a))
  have b := quadratic_integral f (fun x a c => wave_unit _ _ _ _) (edge_cont G σ)
  have k (x : V → C → T) (a : E) : cost (f x a) = (∑ c,
      gap (s (G.a a) (G.b a)) (feature c (x (G.a a))) (feature c (x (G.b a)))) / 8 := by
    rw [e];exact wave_cost _ (hs a) _ _
  simp_rw [k,← sum_div,← neg_div] at b
  refine b.trans (z.trans (exp_le_exp.mpr (sum_le_sum ?_)))
  intro i _
  have a : 0 < D G i := by unfold D;have := hd i;positivity
  have l := div_le_div_of_nonneg_right (radius_le q) a.le
  unfold target siteLog cq
  simp only [div_eq_mul_inv] at l ⊢
  linarith only [l]

theorem leading (q d : ℝ) (hq : 2 ≤ q) (hd : 0 < d) :
    exp (siteLog q d) = exp (((q-1)*log d + cq q)/d) *
    ((q^(q/2) / (2*π)^((q-1)/2)) * d^(-(q-1)/2)) := by
  rw [Real.rpow_def_of_pos (by linarith : 0 < q),Real.rpow_def_of_pos (by positivity : 0 < 2*π),
    Real.rpow_def_of_pos hd,← exp_sub,← exp_add,← exp_add]
  unfold siteLog multiL
  congr 1;ring
end Ice
