import Frontiers.Scatter
/-! Sharp leading term for the one-site integral with unit phase targets.
Convexity separates the old phases from the induced phases. -/
noncomputable section
namespace Ice
open Real Finset Torus MeasureTheory

def phaseLog (m t : ℝ) :=
  (m-1)*binaryL - (m-1)/2 * log t - (m-2)/2 * log m + 2048*(m-1)/(1+t)
def amplify (m t : ℝ) := t*(m+1)/m

lemma amplify_ge {m t : ℝ} (hm : 1 ≤ m) (ht : 0 < t) : t ≤ amplify m t := by
  have p : 0 < m := by linarith
  rw [amplify,le_div_iff₀ p];nlinarith

lemma phase_rec {m t : ℝ} (hm : 1 ≤ m) (ht : 0 < t) :
    logCost binaryL 1 2048 (t*m) + phaseLog m (amplify m t) ≤ phaseLog (m+1) t := by
  have p : 0 < m := by linarith
  have b : 2048/(1+t*m) ≤ 2048/(1+t) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have e : 2048*(m-1)/(1+amplify m t) ≤ 2048*(m-1)/(1+t) :=
    div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith [amplify_ge hm ht])
  unfold phaseLog logCost
  rw [log_mul ht.ne' p.ne',amplify,log_div (by positivity) p.ne',
    log_mul ht.ne' (by positivity)]
  unfold amplify at e
  simp only [div_eq_mul_inv] at b e ⊢
  linarith

lemma phase_mix {m t : ℝ} (hm : 1 ≤ m) (a b : ℝ) :
    exp (-t * (a + b/m)/8) ≤ m/(m+1) * exp (-amplify m t * a/8) +
      (1/(m+1)) * exp (-amplify m t * b/8) := by
  have p : 0 < m := by linarith
  have s : m/(m+1) + 1/(m+1) = 1 := by field_simp
  have u := convexOn_exp.2 (Set.mem_univ (-amplify m t * a/8))
    (Set.mem_univ (-amplify m t * b/8)) (by positivity : 0 ≤ m/(m+1))
    (by positivity : 0 ≤ 1/(m+1)) s
  simp only [smul_eq_mul] at u
  refine le_trans (le_of_eq (congrArg exp ?_)) u
  unfold amplify;field_simp;ring

variable {C : Type} [LinearOrder C]
def phi (s : Finset C) (z : Phases C) (t : ℝ) (x : C → T) := exp (-t * angles s z x/8)
lemma phi_cont (s : Finset C) (z : Phases C) (t : ℝ) : Continuous (phi s z t) := by
  apply Continuous.rexp;apply Continuous.div_const;apply continuous_const.mul
  apply continuous_finset_sum;intro j _
  apply continuous_finset_sum;intro k _
  have c (a : C) : Continuous (fun x : C → T => unitZ (x a)) :=
    unit_cont.comp (show Continuous (fun x : C → T => x a) from continuous_apply _)
  by_cases e : j < k
  · simp only [if_pos e]
    exact ((c _).sub (continuous_const.mul (c _))).norm.pow _
  simp [e,continuous_const]

variable [Fintype C]
lemma phase_reduce {s : Finset C} (ne : s.Nonempty) {i : C} (hi : ∀ j ∈ s, i < j)
    {z : Phases C} (hz : UnitaryPhase z) {t : ℝ} (ht : 0 < t) :
    let m := (s.card : ℝ)
    (∫ x, phi (insert i s) z t x) ≤
      price (t*m) * (m/(m+1) * (∫ x, phi s z (amplify m t) x) +
        (1/(m+1)) * ∫ x, phi s (induced z i) (amplify m t) x) := by
  intro m
  have h : 1 ≤ m := by unfold m;exact_mod_cast (show 1 ≤ s.card from card_pos.mpr ne)
  have ap : 0 < t*m := mul_pos ht (by linarith)
  have I (u : Phases C) : Integrable (phi s u (amplify m t)) :=
    (phi_cont _ _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_const_mul,← integral_const_mul (1/(m+1)),
    ← integral_add ((I z).const_mul _) ((I _).const_mul _),← integral_const_mul]
  apply integral_step i _ _ (phi_cont _ _ _) (continuous_const.mul
    ((continuous_const.mul (phi_cont _ _ _)).add (continuous_const.mul (phi_cont _ _ _))))
  intro x
  let v := bary s (points z i x)
  let f (a : T) := exp (-(t*m)*‖unitZ a-v‖^2/8)
  have e (a : T) : phi (insert i s) z t (shiftAt i x a) =
      f (x i + a) * exp (-t*(angles s z x + angles s (induced z i) x/m)/8) := by
    unfold f;rw [phi,scatter hz ne hi,← exp_add]
    congr 1;unfold v m;ring
  simp_rw [e]
  rw [integral_mul_const,integral_add_left_eq_self f]
  exact mul_le_mul (one_site _ ap v) (phase_mix h _ _) (exp_pos _).le (price_pos ap).le

theorem unit_site (s : Finset C) (ne : s.Nonempty) (z : Phases C) (hz : UnitaryPhase z)
    (t : ℝ) (ht : 0 < t) :
    (∫ x, phi s z t x) ≤ exp (phaseLog s.card t) := by
  induction s using Finset.strongInductionOn generalizing z t with
  | _ s ih =>
    let i := s.min' ne
    have hi : i ∈ s := min'_mem _ _
    let R := s.erase i
    have eq : insert i R = s := insert_erase hi
    rcases R.eq_empty_or_nonempty with e|hr
    · rw [← eq,e]
      simp [phi,angles,halfSum,phaseLog]
    have l (j) (hj : j ∈ R) : i < j :=
      lt_of_le_of_ne (min'_le _ _ (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm
    let m : ℝ := R.card
    have h : 1 ≤ m := by unfold m;exact_mod_cast (show 1 ≤ R.card from card_pos.mpr hr)
    have e := amplify_ge h ht
    have w := phase_reduce hr l hz ht
    have b (v : Phases C) (hv : UnitaryPhase v) :=
      ih R (erase_ssubset hi) hr v hv (amplify m t) (ht.trans_le e)
    have u := add_le_add (mul_le_mul_of_nonneg_left (b z hz) (by positivity : 0 ≤ m/(m+1)))
      (mul_le_mul_of_nonneg_left (b (induced z i) (induced_unit hz i)) (by positivity : 0 ≤ 1/(m+1)))
    rw [← add_mul,← add_div,div_self (by positivity : m+1 ≠ 0),one_mul] at u
    have pp : 0 < t*m := by positivity
    rw [← eq,card_insert_of_not_mem (show i ∉ R from not_mem_erase _ _),Nat.cast_add,Nat.cast_one]
    refine w.trans ((mul_le_mul_of_nonneg_left u (price_pos pp).le).trans ?_)
    have q : price (t*m) = exp (logCost binaryL 1 2048 (t*m)) := by
      unfold logCost
      rw [← log_gaussian pp,exp_add,exp_log (by unfold gaussian;positivity)];rfl
    rw [q,← Real.exp_add]
    exact exp_le_exp.mpr (phase_rec h ht)
end Ice
