import Frontiers.Projection
/-! Embed all phase differences in complex coordinates. Two coordinates
for a reversed pair are redundant, so keep just one and zero the other. -/
noncomputable section
namespace Ice
open Torus Real Finset MeasureTheory
open scoped ComplexConjugate

variable {C : Type} [LinearOrder C] [Fintype C]
def weightC (C : Type) [Fintype C] := 2 / (Fintype.card C : ℝ)
def feature (a : C × C) (x : C → T) : ℂ := (weightC C : ℂ) * embed a x
lemma feature_cont (a : C × C) : Continuous (feature a) :=
  continuous_const.mul (embed_cont _)

def radius (C : Type) [LinearOrder C] [Fintype C] :=
  ∑ a : C × C, if a.1 < a.2 then (weightC C)^2 else 0

lemma fixed_norm (x : C → T) : (∑ a, ‖feature a x‖^2) = radius C := by
  apply sum_congr rfl;intro a _
  by_cases e : a.1 < a.2 <;> simp [feature,embed,e,norm_mul,unit_norm,Complex.norm_real,sq_abs]

theorem multi_site (hq : 2 ≤ (Fintype.card C : ℝ)) :
    SiteBound (feature (C:=C)) (multiL (Fintype.card C)) (Fintype.card C - 1)
      (multiB (Fintype.card C)) := by
  intro p hp z
  let a := weightC C
  have ap : 0 < a := by unfold a weightC;exact div_pos (by norm_num) (by linarith)
  have az : (a : ℂ) ≠ 0 := by exact_mod_cast ap.ne'
  let v (i : C × C) := z i / a
  have e (x : C → T) (i : C × C) :
      ‖feature i x - z i‖^2 = a^2 * ‖embed i x - v i‖^2 := by
    have m : feature i x - z i = (a:ℂ) * (embed i x - v i) := by
      rw [mul_sub,show (a:ℂ) * v i = z i from mul_div_cancel₀ _ az];rfl
    rw [m,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  have g (x : C → T) : siteDensity feature p z x = exp (-(p*a^2) * dev v x / 8) := by
    unfold siteDensity dev;simp_rw [e,← mul_sum]
    congr 1;ring
  simp_rw [g]
  exact (any_site (by linarith) v (show 0 < p*a^2 by positivity)).trans
    (exp_le_exp.mpr (rescale_site hq hp))

def wave (s : ℝ) (x y : C → T) (i : C) : ℂ :=
  unitZ (x i) * (if s = 1 then conj (unitZ (y i)) else unitZ (y i))

omit [LinearOrder C] [Fintype C] in
lemma wave_unit (s : ℝ) (x y : C → T) (i : C) : ‖wave s x y i‖ = 1 := by
  unfold wave;split <;> simp [norm_mul,unit_norm]

lemma feature_gap (s : ℝ) (hs : |s| = 1) (x y : C → T) (a : C × C) :
    gap s (feature a x) (feature a y) =
      if a.1 < a.2 then weightC C ^ 2 * ‖wave s x y a.1 - wave s x y a.2‖^2 else 0 := by
  by_cases e : a.1 < a.2
  · rw [if_pos e]
    have mul (b c : ℂ) : ‖(weightC C : ℂ)*b - (weightC C : ℂ)*c‖^2 =
        weightC C ^ 2 * ‖b-c‖^2 := by
      rw [← mul_sub,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    have b : gap (-1) (feature a x) (feature a y) = ‖feature a x - conj (feature a y)‖^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply];simp [gap,sq]
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hs with rfl|rfl
    · rw [gap_one,feature,feature,mul]
      simp only [embed,if_pos e,wave,if_true]
      rw [rotation _ _ _ _ (unit_norm _) (by simp [unit_norm]),starRingEnd_apply]
      simp [mul_comm]
    rw [b,feature,feature,map_mul,Complex.conj_ofReal,mul]
    have d : (-1 : ℝ) ≠ 1 := by norm_num
    simp only [embed,if_pos e,wave,if_neg d]
    rw [rotation _ _ _ _ (unit_norm _) (unit_norm _)]
    simp [mul_comm]
  simp [feature,embed,e,gap]

theorem wave_cost (s : ℝ) (hs : |s| = 1) (x y : C → T) :
    cost (wave s x y) = (∑ a, gap s (feature a x) (feature a y))/8 := by
  let f (j k) := ‖wave s x y j - wave s x y k‖^2
  have b : dispersion (wave s x y) = 2 * halfSum univ f :=
    twice _ _ (fun j k => by rw [norm_sub_rev]) (by simp [f])
  have a : (∑ i, gap s (feature i x) (feature i y)) = weightC C^2 * halfSum univ f := by
    rw [Fintype.sum_prod_type]
    simp only [feature_gap s hs,halfSum,f,mul_sum,mul_ite,mul_zero]
  rw [cost,b,a,weightC];ring
end Ice
