module
public import L.Tail

@[expose] public section
noncomputable section
namespace Lag
open Complex MeasureTheory Set Filter Topology

def level (z : ℂ) (x s : ℝ) := ray z x - s/(2*z)
def edge (x : ℝ) := 2*(1-Real.cos x)
def slice (b j : ℕ) (x s : ℝ) := traceArc (fun z => z^j * level z x s ^ b / sinh z)

theorem edge_range (x : ℝ) : edge x ∈ Icc 0 4 := by
  unfold edge
  constructor <;> linarith [Real.cos_le_one x,Real.neg_one_le_cos x]

theorem ang_sinh_ne (x : ℝ) : sinh (ang x) ≠ 0 :=
  right_ne_zero_of_mul (by rw [←chart_sinh]; exact disc_chart (ang_disc _) (ang_ne _) :
    2*exp (ang x) * sinh (ang x) ≠ 0)

theorem compact_deriv {F G : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry F))
    (hg : Continuous (Function.uncurry G)) (hd : ∀ x t, HasDerivAt (fun u => F u t) (G x t) x)
    (a b x : ℝ) : HasDerivAt (fun u => ∫ t in a..b, F u t) (∫ t in a..b, G x t) x := by
  let s := Icc (x-1) (x+1)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_uIcc :
    IsCompact (s ×ˢ uIcc a b)).exists_bound_of_continuousOn hg.continuousOn
  have h₁ (u) : Continuous (F u) := hf.comp (continuous_const.prodMk continuous_id)
  have h₂ (u) : Continuous (G u) := hg.comp (continuous_const.prodMk continuous_id)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=G) (bound:=fun _ => C)
    (show s ∈ 𝓝 x from Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun u => (h₁ u).aestronglyMeasurable) ((h₁ x).intervalIntegrable a b)
    (h₂ x).aestronglyMeasurable (Eventually.of_forall fun t ht u hu =>
      hC (u,t) ⟨hu,uIoc_subset_uIcc ht⟩)
    (continuous_const.intervalIntegrable a b)
    (Eventually.of_forall fun t _ u _ => hd u t)).2

def arcPart (b j : ℕ) (x s u : ℝ) :=
  (ang u * (ang u ^ j * level (ang u) x s ^ b / sinh (ang u))).re

theorem part_ct {α : Type} [TopologicalSpace α] {x s u : α → ℝ}
    (b j) (hx : Continuous x) (hs : Continuous s) (hu : Continuous u) :
    Continuous (fun a => arcPart b j (x a) (s a) (u a)) := by
  have ha : Continuous (fun a => ang (u a)) := cont_ang.comp hu
  unfold arcPart level ray cosh
  fun_prop (disch:=intros; first | apply ang_sinh_ne | apply mul_ne_zero two_ne_zero (ang_ne _))

theorem slice_ct (b j : ℕ) : Continuous (Function.uncurry (slice b j)) :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume)
    (f:=fun (p : ℝ × ℝ) t => arcPart b j p.1 p.2 t)
    (part_ct b j continuous_fst.fst continuous_fst.snd continuous_snd) 0 Real.pi).div_const Real.pi

theorem part_deriv (b j : ℕ) (x s u : ℝ) :
    HasDerivAt (fun v => arcPart (b+1) (j+1) x v u) (-((b:ℝ)+1)/2 * arcPart b j x s u) s := by
  let z := ang u
  have hz := ang_ne u
  have he : HasDerivAt (fun v => level z x v) (-(1/(2*z))) s := by
    simpa only [level,ofReal_one] using!
      (((hasDerivAt_id' s).ofReal_comp.div_const (2*z)).const_sub (ray z x))
  have hh := ((((he.pow (b+1)).const_mul (z^(j+1))).div_const (sinh z)).const_mul z)
  have hd := reCLM.hasFDerivAt.comp_hasDerivAt s hh
  convert hd using 1 <;> try rfl
  have hr (c : ℝ) (w : ℂ) : c * w.re = ((c:ℂ)*w).re := by simp
  unfold arcPart
  rw [hr]
  simp only [reCLM_apply]
  congr 1
  simp only [Nat.add_sub_cancel,ofReal_div,ofReal_neg,ofReal_add,ofReal_natCast,ofReal_one,
    ofReal_ofNat,pow_succ,Nat.cast_add,Nat.cast_one]
  unfold z
  field_simp

theorem slice_deriv (b j : ℕ) (x s : ℝ) :
    HasDerivAt (slice (b+1) (j+1) x) (-((b:ℝ)+1)/2 * slice b j x s) s := by
  have h := compact_deriv (F:=arcPart (b+1) (j+1) x)
    (G:=fun s u => -((b:ℝ)+1)/2 * arcPart b j x s u)
    (part_ct _ _ continuous_const continuous_fst continuous_snd)
    (Continuous.mul (continuous_const (y:= -((b:ℝ)+1)/2)) (part_ct b j (continuous_const (y:=x)) continuous_fst continuous_snd))
    (part_deriv b j x) 0 Real.pi s
  rw [intervalIntegral.integral_const_mul] at h
  simpa only [mul_div_assoc] using! h.div_const Real.pi
end Lag
