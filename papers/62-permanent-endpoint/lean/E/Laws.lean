module
public import E.Layer

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Equiv Real
open scoped Classical ComplexConjugate
variable {F G I : Type} [Field F] [Fintype F] [AddCommGroup G] [Fintype G]
  [Fintype I] {l a b B : ℝ} {n m : ℕ}

def DecayLaw (l a : ℝ) (p : Dist F) :=
  ∀ χ : CharF F, ‖coef p χ‖ ≤ exp (-(l*a)*loss χ 1)

def reduceWt (e : Perm (Fin (n+2))) (w : Fin (n+2) → ℝ) :=
  add (w (e 0)+w (e (Fin.succ 0))) (fun i : Fin n => w (e i.succ.succ))

def dropWt (e : Perm (Fin (n+3))) (w : Fin (n+3) → ℝ) :=
  fun i : Fin n => w (e i.succ.succ.succ)

variable [Module F G] [DecidableEq I]

theorem probe_decay {w : I → ℝ} (p : I → Dist F) (h : ∀ i, DecayLaw l (w i) (p i))
    (v : I → G) (z : G) (χ : CharF G) : |probe p v z χ| ≤ decay l w v χ := by
  refine (probe_norm p v z χ).trans ?_
  rw [decay,mul_sum,Real.exp_sum]
  refine product_real_le (fun _ _ => norm_nonneg _) ?_
  intro i _
  have a : pull χ (v i) (1:F) = χ (v i) := by change χ ((1:F) • v i) = _;rw [one_smul]
  simpa only [loss,a,neg_mul,mul_assoc] using h i (pull χ (v i))

variable [Nonempty I]

theorem probe_cost {w : I → ℝ} {f e u : ℝ} {b : Dist I} (a : Layer e l w b f u)
    (p : I → Dist F) (h : ∀ i, DecayLaw l (w i) (p i)) (v : I → G)
    (z : G) (s : Finset I) {d : ℝ} (hp : 0 ≤ d) (ha : ∀ i ∈ s, d ≤ l*w i) :
    pr (joint p) (fun x => lin v x = z) ≤
      (1-f)*avg (fourier G) (mainTerm d (10/e) v s) + f*coll b v + u := by
  have t (χ : CharF G) := (le_abs_self _).trans ((probe_decay p h v z χ).trans (a.split v s χ hp ha))
  have y := avg_le (fourier G) t
  rw [avg_add,avg_add,avg_mul,avg_mul,avg_const,mean_power,fourier_sum,
    probe_sum,mul_div_cancel_left₀ _ (size_pos _).ne'] at y
  exact y
theorem probe_fine {w : I → ℝ} {f e u : ℝ} {b : Dist I} (a : Layer e l w b f u)
    (p : I → Dist F) (h : ∀ i, DecayLaw l (w i) (p i)) (v : I → G)
    (z : G) (s : Finset I) (hs : l*s.card ≤ 1) :
    pr (joint p) (fun x => lin v x = z) ≤
      (1-f)*avg (fourier G) (doubleTerm l (fine e) v s) + f*coll b v + u := by
  have t (χ : CharF G) := (le_abs_self _).trans ((probe_decay p h v z χ).trans (a.precise v s χ hs))
  have y := avg_le (fourier G) t
  rw [avg_add,avg_add,avg_mul,avg_mul,avg_const,mean_power,fourier_sum,
    probe_sum,mul_div_cancel_left₀ _ (size_pos _).ne'] at y
  exact y
