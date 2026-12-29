module
public import P.Pool

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Real Data Function Finset
open scoped Classical
variable {I J G F : Type} [Fintype I] [Fintype J] [Nonempty J]
  [Fintype G] [AddCommGroup G] {ι : J → I} {w : I → ℝ}
  {x H l u f : ℝ} {b : Dist I}

def focus (ι : J → I) := push (flat J) ι
def branch (ι : J → I) (l e : ℝ) (v : I → G) (S : Finset I) (χ : CharF G) :=
  (power (flat J) (v ∘ ι) χ)^2 * atten l e v S χ

omit [Fintype G] [AddCommGroup G] in
theorem focus_coll (ι : J → I) (v : I → G) :
    coll (focus ι) v = coll (flat J) (v ∘ ι) := by
  simp only [coll,focus,push_avg,comp_apply]

theorem focus_diag (i : Injective ι) : avg (focus ι) (focus ι).wt = 1/size J := by
  rw [focus,push_avg]
  refine Eq.trans ?_ (avg_const (flat J) _)
  apply avg_eq
  intro j
  change avg (flat J) (fun k => ind (ι k = ι j)) = _
  simp [avg,i.eq_iff,ind,flat]

theorem Pool.split (a : Pool ι w l x H) (matchWt : ∀ i, total w * b.wt i = w i)
    (v : I → G) (S : Finset I) (χ : CharF G) :
    decay l w v χ ≤ (1-1/x^2)*branch ι l (1/x) v S χ +
      1/x^2*power b v χ + exp (1/x-l*total w) := by
  have c : l * (∑ i, w i) * (1-(mass b v χ).re) = l * ∑ i, w i * loss χ (v i) := by
    rw [mul_assoc,re_cost,avg,mul_sum (a:=∑ i, w i)]
    congr 1
    exact sum_congr rfl fun i _ => by rw [← mul_assoc (∑ i, w i),← total,matchWt]
  let g (i : I) := loss χ (v i)
  have nn (i) : 0 ≤ g i := loss_nn _ _
  have u := pow_le_pow_left₀ (sq_nonneg _) (re_power (flat J) (v ∘ ι) χ) 2
  rw [← pow_mul,re_cost] at u
  have y := split_cost a.xp a.thick (avg_nonneg (flat J) fun j => nn (ι j))
    (a.far_sum g nn (fun i => loss_le _ _)) c (re_power _ _ _)
    (mul_nonneg a.lp.le (sum_nonneg (s:=S) fun i _ => nn i)) (a.surplus_sum g nn S) u
  rw [decay,neg_mul,branch,atten,neg_mul,mul_right_comm l,mul_comm (l*_)]
  exact y

variable {e : ℝ} [Field F]

omit [Fintype I] in
theorem selected_mean (ι : J → I) (v : I → G) (P : J → J → J → Prop)
    (w : ∀ a b c d, v (ι a)+v (ι b) = v (ι c)+v (ι d) → P a b c)
    (s : Finset I) (h : Separate F v s) (he : 0 < e) (u : e ≤ 1) (p : 0 < l) :
    avg (fourier G) (branch ι l e v s) ≤
      exp (-(l*(1-e)^2)*s.card) * (coll (flat J) (v ∘ ι) - 1/size J) +
      (16/size J^4)*triples P + exp (-(e^2/8)*s.card) := by
  let c := exp (-(l*(1-e)^2)*s.card)
  have cn : 0 ≤ c := (exp_pos _).le
  have cu : c ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))
  have a (χ : CharF G) : branch ι l e v s χ ≤
      c * (power (flat J) (v ∘ ι) χ)^2 + over e v s χ := by
    apply le_trans (mul_le_mul_of_nonneg_left (atten_large he u p v s χ) (sq_nonneg _))
    rw [mul_add,mul_comm _ (exp _)]
    exact add_le_add le_rfl (mul_le_of_le_one_left
      ((exp_pos _).le.trans (over_exp he u v s χ))
      (pow_le_one₀ (power_nn _ _ _) (power_le _ _ _)))
  refine (avg_le (fourier G) a).trans ?_
  rw [avg_add,avg_mul]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left (fourth_mean (v ∘ ι) P w) cn).trans
    rw [mul_add]
    have z : 0 ≤ triples P :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _
    exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) cu)
  rw [fourier_sum,div_le_iff₀ (size_pos G),mul_comm]
  exact over_sum _ _ h


variable [Fintype F] [Module F G] [DecidableEq I]

theorem Pool.probe (a : Pool ι w l x H) (matchWt : ∀ i, total w * b.wt i = w i)
    (p : I → Dist F) (h : ∀ i, DecayLaw l (w i) (p i)) (v : I → G)
    (z : G) (S : Finset I) :
    pr (joint p) (fun y => lin v y = z) ≤
      (1-1/x^2)*avg (fourier G) (branch ι l (1/x) v S) +
      1/x^2*coll b v + exp (1/x-l*total w) := by
  have t (χ : CharF G) := (le_abs_self _).trans
    ((probe_decay p h v z χ).trans (a.split matchWt v S χ))
  have y := avg_le (fourier G) t
  rw [avg_add,avg_add,avg_mul,avg_mul,avg_const,mean_power,fourier_sum,
    probe_sum,mul_div_cancel_left₀ _ (size_pos _).ne'] at y
  exact y
