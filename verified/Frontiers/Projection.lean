import Frontiers.Displacement

/-! Project arbitrary complex targets onto individual circles. Their
phases need not arise from a consistent tuple of vertex angles. -/
noncomputable section
namespace Ice
open Torus Real Finset MeasureTheory
open scoped ComplexConjugate

def direction (z : ℂ) : ℂ := if z=0 then 1 else z/(‖z‖:ℂ)
lemma direction_norm (z : ℂ) : ‖direction z‖ = 1 := by
  unfold direction;split
  · exact norm_one
  rename_i ne
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr ne)]
lemma radial_eq (z : ℂ) : (‖z‖:ℂ) * direction z = z := by
  by_cases b : z = 0
  · simp [b]
  rw [direction,if_neg b,mul_div_cancel₀ _ (by exact_mod_cast (norm_ne_zero_iff.mpr b) : (‖z‖:ℂ) ≠ 0)]

lemma projection (u v z : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u * conj v - z‖^2 = |1 - ‖z‖|^2 + ‖z‖ * ‖u - direction z * v‖^2 := by
  have e : ‖u * conj v‖ = 1 := by rw [norm_mul,Complex.norm_conj,hv,hu,one_mul]
  have b := center_identity _ _ e (direction_norm z) ‖z‖
  rw [radial_eq] at b
  have r : 4 - ‖u*conj v + direction z‖^2 = ‖u*conj v - direction z‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_sub,Complex.normSq_add,
      Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,e,direction_norm];ring
  have m : ‖u*conj v - direction z‖ = ‖u - direction z * v‖ := by
    have a : conj v * v = 1 := by rw [mul_comm];exact unit_product hv
    rw [← mul_one ‖_‖,← hv,← norm_mul,sub_mul,mul_assoc,a,mul_one]
  rw [b,r,m,sq_abs,sub_sq_comm]

variable {C : Type} [LinearOrder C] [Fintype C]
def embed (a : C × C) (x : C → T) : ℂ :=
  if a.1 < a.2 then unitZ (x a.1) * conj (unitZ (x a.2)) else 0
def displacement (z : C × C → ℂ) (a : C × C) :=
  if a.1 < a.2 then |1 - ‖z a‖| else 0
def dev (z : C × C → ℂ) (x : C → T) := ∑ a, ‖embed a x - z a‖^2

omit [Fintype C] in
lemma embed_cont (a : C × C) : Continuous (embed a) := by
  have h (i : C) : Continuous (fun x : C → T => unitZ (x i)) :=
    unit_cont.comp (show Continuous (fun x : C → T => x i) from continuous_apply _)
  unfold embed
  by_cases b : a.1 < a.2
  · simp only [b,if_true];exact (h _).mul (h _).star
  simp [b,continuous_const]

lemma dev_cont (z : C × C → ℂ) : Continuous (dev z) :=
  continuous_finset_sum _ fun _ _ => ((embed_cont _).sub continuous_const).norm.pow _

theorem project_all [Nonempty C] (z : C × C → ℂ) :
    ∃ (a : ℝ) (v : Phases C), 0 ≤ a ∧ UnitaryPhase v ∧
      ∀ x : C → T, a^2 + max 0 (1-a) * angles univ v x ≤ dev z x := by
  obtain ⟨i,hi,m⟩ := exists_max_image univ (displacement z) univ_nonempty
  let a := displacement z i
  let v : Phases C := fun j k => direction (z (j,k))
  have nn : 0 ≤ a := by unfold a displacement;split <;> simp
  refine ⟨a,v,nn,fun _ _ => direction_norm _,?_⟩
  intro x
  let f (b : C × C) := if b.1 < b.2 then
    ‖unitZ (x b.1) - v b.1 b.2 * unitZ (x b.2)‖^2 else 0
  have eq : angles univ v x = ∑ b, f b := by rw [Fintype.sum_prod_type];rfl
  have z' : a^2 ≤ ∑ b, displacement z b ^ 2 :=
    single_le_sum (f:=fun b => displacement z b ^ 2) (fun _ _ => sq_nonneg _) hi
  rw [eq,mul_sum]
  refine (add_le_add z' le_rfl).trans ?_
  rw [← sum_add_distrib]
  apply sum_le_sum;intro b hb
  by_cases l : b.1 < b.2
  · have d : |1-‖z b‖| ≤ a := by simpa only [displacement,if_pos l] using m b hb
    have q : max 0 (1-a) ≤ ‖z b‖ := max_le (norm_nonneg _) (by linarith [(le_abs_self _).trans d])
    simp only [f,displacement,embed,l,if_true,projection _ _ _ (unit_norm _) (unit_norm _)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right q (sq_nonneg _))
  simp [f,displacement,l,sq_nonneg]

theorem any_site (hq : 1 ≤ (Fintype.card C:ℝ)) (z : C × C → ℂ) {t : ℝ} (ht : 0 < t) :
    (∫ x, exp (-t * dev z x/8)) ≤
      exp (logCost (lead (Fintype.card C)) (Fintype.card C - 1) (allowance (Fintype.card C)) t) := by
  haveI : Nonempty C := Fintype.card_pos_iff.mp (by exact_mod_cast hq : 1 ≤ Fintype.card C)
  obtain ⟨a,v,nn,hv,d⟩ := project_all z
  have coarseBound (e : t ≤ 1 ∨ 1/2 ≤ a) :
      (∫ x, exp (-t * dev z x/8)) ≤ exp (1/32 - t/32) := by
    have k (x : C → T) : a^2 ≤ dev z x := by
      have b : 0 ≤ angles univ v x := by
        apply sum_nonneg;intro j _;apply sum_nonneg;intro k _;split <;> simp [sq_nonneg]
      exact (le_add_of_nonneg_right (mul_nonneg (le_max_left _ _) b)).trans (d x)
    have l := integral_mono_of_nonneg (μ:=volume) (f:=fun x => exp (-t * dev z x/8))
      (g:=fun _ => exp (1/32 - t/32)) (Filter.Eventually.of_forall fun _ => (exp_pos _).le)
      (integrable_const _) (Filter.Eventually.of_forall fun x => by
        rw [exp_le_exp]
        rcases e with e|e
        · nlinarith only [e,mul_nonneg ht.le ((sq_nonneg _).trans (k x))]
        have b : 1/4 ≤ dev z x := by nlinarith [k x]
        nlinarith only [mul_le_mul_of_nonneg_left b ht.le])
    simpa using l
  by_cases e : t ≤ 1 ∨ 1/2 ≤ a
  · exact (coarseBound e).trans (exp_le_exp.mpr (coarse_case hq ht))
  push_neg at e
  have p : 0 < t*(1-a) := mul_pos ht (by linarith [e.2])
  have m : (∫ x, exp (-t * dev z x/8)) ≤
      exp (-t*a^2/8) * ∫ x, phi univ v (t*(1-a)) x := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => (exp_pos _).le)
      ((continuous_const.mul (phi_cont _ _ _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [phi,← exp_add,exp_le_exp]
    have s := d x
    rw [max_eq_right (by linarith [e.2] : 0 ≤ 1-a)] at s
    nlinarith only [mul_le_mul_of_nonneg_left s ht.le]
  refine (m.trans (mul_le_mul_of_nonneg_left (unit_site _ univ_nonempty v hv _ p) (exp_pos _).le)).trans ?_
  rw [← exp_add,card_univ,exp_le_exp]
  exact near_case hq e.1.le nn e.2.le
end Ice
