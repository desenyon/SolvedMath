module
public import E.Extraction
public import E.Linear

@[expose] public section
noncomputable section
namespace Expo
open Finset Real
open scoped Classical
variable {I G : Type} [Fintype I] [Nonempty I] [AddCommGroup G] [Fintype G]
  {l e f u x : ℝ} {w : I → ℝ} {b : Dist I}

def decay (l : ℝ) (w : I → ℝ) (v : I → G) (χ : CharF G) :=
  exp (-l * ∑ i, w i * loss χ (v i))

structure Layer (x l : ℝ) (w : I → ℝ) (b : Dist I) (f u : ℝ) : Prop where
  lp : 0 < l
  lb : ∀ i, 1 ≤ w i
  matchWt : ∀ i, (∑ j, w j) * b.wt i = w i
  thick : 1000 ≤ x
  width : x = l*size I
  first : f = 1/x^2
  last : exp (1/x-l*∑ i, w i) ≤ u

omit [Nonempty I] in
theorem Layer.pos (h : Layer x l w b f u) : 0 ≤ f := by rw [h.first];positivity

omit [Nonempty I] in
theorem Layer.cap (h : Layer x l w b f u) : f ≤ 1 := by
  have t := h.thick
  have p : 0 < x := by linarith
  rw [h.first,div_le_iff₀ (by positivity)]
  nlinarith

omit [Nonempty I] in
theorem Layer.nonneg (h : Layer x l w b f u) : 0 ≤ u :=
  (exp_pos _).le.trans h.last

omit [Nonempty I] [Fintype G] in
theorem re_power (b : Dist I) (v : I → G) (χ : CharF G) :
    (1-(1-(mass b v χ).re))^2 ≤ power b v χ := by
  rw [sub_sub_cancel]
  simpa only [sq_abs,power] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (mass b v χ)) 2

omit [Nonempty I] [Fintype G] in
theorem re_cost (b : Dist I) (v : I → G) (χ : CharF G) :
    1-(mass b v χ).re = avg b (fun i => loss χ (v i)) := by
  rw [mass_re]
  simp only [loss,avg_sub,avg_const]

omit [Nonempty I] in
theorem Layer.subset (h : Layer x l w b f u) (v : I → G) (χ : CharF G)
    (S : Finset I) {a : ℝ} (ha : ∀ i ∈ S, a ≤ l*w i) :
    a * ∑ i ∈ S, loss χ (v i) ≤ l * ∑ i, w i * loss χ (v i) := by
  rw [mul_sum,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun i _ _ => mul_nonneg h.lp.le (mul_nonneg (by linarith [h.lb i]) (loss_nn _ _))))
  exact sum_le_sum fun i hi => by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right (ha i hi) (loss_nn _ _)

theorem Layer.bridge (h : Layer x l w b f u) (v : I → G) (χ : CharF G)
    {j : ℕ} {B R : ℝ} (hb : 0 ≤ B) (hu : B ≤ l * ∑ i, w i * loss χ (v i))
    (pr : 0 ≤ R) (hr : (1-(1-(mass (flat I) v χ).re))^j ≤ R)
    (cost : ∀ y a : ℝ, 0 ≤ y → y ≤ 1/2 → x*y ≤ a → B ≤ a →
      j*y ≤ (a-(1-e)*B-1/x^2*a)*(1-y)) :
    decay l w v χ ≤ (1-f)*(R*exp (-((1-e)*B))) + f*power b v χ + u := by
  have n : 0 ≤ 1-(mass (flat I) v χ).re := by
    rw [re_cost]
    exact avg_nonneg _ fun _ => loss_nn _ _
  have g : x ≤ l * ∑ i, w i := by
    rw [h.width]
    apply mul_le_mul_of_nonneg_left _ h.lp.le
    simpa [size] using sum_le_sum (s:=univ) fun i _ => h.lb i
  have q : x * (1-(mass (flat I) v χ).re) ≤ l * ∑ i, w i * loss χ (v i) := by
    rw [h.width,re_cost,flat_sum,mul_assoc,mul_div_cancel₀ _ (size_pos _).ne']
    exact h.subset v χ univ (fun i _ => le_mul_of_one_le_right h.lp.le (h.lb i))
  have a : l * (∑ i, w i) * (1-(mass b v χ).re) = l * ∑ i, w i * loss χ (v i) := by
    rw [mul_assoc,re_cost,avg,mul_sum (a:=∑ i, w i)]
    congr 1
    exact sum_congr rfl fun i _ => by rw [← mul_assoc (∑ i, w i),h.matchWt]
  have t := extraction h.thick g n q a (re_power b v χ) hb hu
    (fun z => cost _ _ n z q hu)
  have p := sub_nonneg.mpr h.cap
  rw [decay,neg_mul,h.first]
  rw [h.first] at p
  rcases t with t|⟨_,t⟩
  · exact t.trans (add_le_add (add_le_add_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (exp_pos _).le) p) _) h.last)
  rw [add_assoc]
  apply le_add_of_nonneg_of_le (by positivity)
  exact t.trans (add_le_add le_rfl h.last)

theorem Layer.split (h : Layer x l w b f u) (v : I → G) (S : Finset I)
    (χ : CharF G) {a : ℝ} (hp : 0 ≤ a) (ha : ∀ i ∈ S, a ≤ l*w i) :
    decay l w v χ ≤ (1-f) * mainTerm a (10/x) v S χ + f * power b v χ + u := by
  have m := sum_nonneg (s:=S) fun i _ => loss_nn χ (v i)
  have g := pow_le_pow_left₀ (sq_nonneg _) (re_power (flat I) v χ) 2
  rw [← pow_mul] at g
  unfold mainTerm atten
  rw [neg_mul,mul_right_comm a,mul_comm (a*_)]
  exact h.bridge v χ (mul_nonneg hp m) (h.subset v χ S ha) (sq_nonneg _) g
    (by intro y t hy uy ht hu;simpa using fourth_factor h.thick hy uy ht hu)

theorem Layer.precise (h : Layer x l w b f u) (v : I → G) (S : Finset I)
    (χ : CharF G) (hs : l*S.card ≤ 1) :
    decay l w v χ ≤ (1-f) * doubleTerm l (fine x) v S χ + f * power b v χ + u := by
  have m := sum_nonneg (s:=S) fun i _ => loss_nn χ (v i)
  have d := h.subset v χ S (fun i _ => le_mul_of_one_le_right h.lp.le (h.lb i))
  have t := sum_le_sum (s:=S) fun i _ => loss_le χ (v i)
  rw [sum_const,nsmul_eq_mul] at t
  unfold doubleTerm atten
  rw [neg_mul,mul_right_comm l,mul_comm (l*_)]
  exact h.bridge v χ (mul_nonneg h.lp.le m) d (power_nn _ _ _) (re_power (flat I) v χ)
    (by intro y z hy uy ht hu;push_cast;exact fine_factor h.thick hy uy ht (mul_nonneg h.lp.le m) hu
          (by linarith only [mul_le_mul_of_nonneg_left t h.lp.le,hs]))
