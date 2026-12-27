module
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
@[expose] public section
noncomputable section
namespace Lag.Layers
open Set Filter Topology

abbrev Data (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Bool → E × E × (E →L[ℝ] E)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def parity (i : ℕ) : Bool := decide (i % 2 = 0)
def unit (i : ℕ) := ((i:ℝ)+1)⁻¹
def slot (i : ℕ) : Data E →L[ℝ] E × E × (E →L[ℝ] E) :=
  ContinuousLinearMap.proj (parity i)
def coef (i : ℕ) : Data E →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E _).comp (slot i) +
    unit i • (ContinuousLinearMap.fst ℝ E _).comp ((ContinuousLinearMap.snd ℝ E _).comp (slot i))
def move (i : ℕ) : Data E →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.snd ℝ E _).comp ((ContinuousLinearMap.snd ℝ E _).comp (slot i))

def term (i : ℕ) : ℕ → Data E → E
  | 0, a => coef i a
  | n+1, a => unit i • move i a (term (i+1) n a)

theorem unit_pos (i : ℕ) : 0 < unit i := by unfold unit;positivity
theorem unit_le (i : ℕ) : unit i ≤ 1 :=
  inv_le_one_of_one_le₀ (by simp)
theorem norm_unit (i : ℕ) : ‖unit i‖ = unit i :=
  (Real.norm_of_nonneg (unit_pos _).le)

theorem slot_le (i : ℕ) (a : Data E) : ‖slot i a‖ ≤ ‖a‖ :=
  norm_le_pi_norm a _

theorem move_le (i : ℕ) (a : Data E) : ‖move i a‖ ≤ ‖a‖ :=
  (norm_prod_le_iff.mp (norm_prod_le_iff.mp (slot_le i a)).2).2

theorem coef_le (i : ℕ) (a : Data E) : ‖coef i a‖ ≤ 2*‖a‖ := by
  obtain ⟨h,k⟩ := norm_prod_le_iff.mp (slot_le i a)
  change ‖(slot i a).1 + unit i • (slot i a).2.1‖ ≤ _
  rw [two_mul]
  refine (norm_add_le _ _).trans (add_le_add h ?_)
  rw [norm_smul,norm_unit]
  exact (mul_le_of_le_one_left (norm_nonneg _) (unit_le i)).trans (norm_prod_le_iff.mp k).1

theorem term_diff (i n : ℕ) (a : Data E) : DifferentiableAt ℝ (term i n) a := by
  induction n generalizing i with
  | zero => exact (coef (E:=E) i).hasFDerivAt.differentiableAt
  | succ n ih =>
    rw [show term (E:=E) i (n+1) = fun a => unit i • move i a (term (i+1) n a) from rfl]
    exact ((move (E:=E) i).hasFDerivAt.differentiableAt.clm_apply (ih _)).const_smul _

def field (i n : ℕ) (a v : Data E) := fderiv ℝ (term i n) a v

theorem field_zero (i : ℕ) (a v : Data E) : field i 0 a v = coef i v := by
  change fderiv ℝ (⇑(coef i)) a v = _
  rw [ContinuousLinearMap.fderiv]

theorem field_next (i n : ℕ) (a v : Data E) :
    field i (n+1) a v = unit i • (move i a (field (i+1) n a v) +
      move i v (term (i+1) n a)) := by
  have hh := ((move i).hasFDerivAt.clm_apply (term_diff (i+1) n a).hasFDerivAt).const_smul (unit i)
  exact congrArg (fun l : Data E →L[ℝ] E => l v) hh.fderiv

def env (R : ℝ) (i : ℕ) : ℕ → ℝ
  | 0 => 2
  | n+1 => unit i * (2*R*env R (i+1) n)

theorem env_pos {R : ℝ} (h : 0 ≤ R) (i n) : 0 ≤ env R i n := by
  induction n generalizing i with
  | zero => norm_num [env]
  | succ n ih => exact mul_nonneg (unit_pos _).le (mul_nonneg (by positivity) (ih _))

theorem env_formula (R : ℝ) (i n : ℕ) :
    env R i n = 2*(2*R)^n * i.factorial / ((i+n).factorial:ℝ) := by
  induction n generalizing i with
  | zero => simp [env];field_simp
  | succ n ih =>
    rw [env,ih,unit,Nat.factorial_succ i,show i+1+n=i+n.succ by omega,pow_succ]
    push_cast
    field_simp

theorem env_sum {R : ℝ} (h : 0 ≤ R) (i : ℕ) : Summable (env R i) := by
  apply Summable.of_nonneg_of_le (env_pos h i) _
    ((Real.summable_pow_div_factorial (2*R)).mul_left (2*(i.factorial:ℝ)))
  intro n
  rw [env_formula,←mul_div_assoc,mul_right_comm (2:ℝ)]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Nat.cast_le.mpr (Nat.factorial_le (by omega)))

theorem estimates {R : ℝ} (a v : Data E) (ha : ‖a‖ ≤ R) (i n : ℕ) :
    ‖term i n a‖ ≤ env R i n * R ∧ ‖field i n a v‖ ≤ env R i n * ‖v‖ := by
  have hr := (norm_nonneg _).trans ha
  induction n generalizing i with
  | zero =>
    rw [field_zero,show env R i 0 = 2 by simp [env]]
    exact ⟨(coef_le i a).trans (by gcongr),coef_le i v⟩
  | succ n ih =>
    obtain ⟨h,k⟩ := ih (i+1)
    have e := env_pos hr (i+1) n
    have h₁ := (move_le i a).trans ha
    have h₂ := move_le i v
    rw [term,field_next,norm_smul,norm_smul,norm_unit,env]
    constructor
    · rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (unit_pos _).le
      apply ((move i a).le_opNorm _).trans
      refine (mul_le_mul h₁ h (norm_nonneg _) hr).trans ?_
      nlinarith only [mul_nonneg e (sq_nonneg R)]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (unit_pos _).le
    apply (norm_add_le _ _).trans
    refine (add_le_add (((move i a).le_opNorm _).trans (mul_le_mul h₁ k (norm_nonneg _) hr))
      (((move i v).le_opNorm _).trans (mul_le_mul h₂ h (norm_nonneg _) (norm_nonneg _)))).trans_eq ?_
    ring
end Lag.Layers
