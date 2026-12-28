module
public import R.Bound

@[expose] public section
noncomputable section
namespace Ratios

abbrev Site (d : ℕ) := Bool × Word d
abbrev Point (d : ℕ) := Option (Site d)
variable {d : ℕ} {r : ℝ}

def liftK (x y : Word d → Word d → Site d) : Ker (Site d) →ₗ[ℝ] Ker (Word d) where
  toFun z i j := z (x i j) (y i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def block (d : ℕ) (r : ℝ) (a b : Bool) : Ker (Site d) →ₗ[ℝ] ℝ :=
  (channel r d).comp (liftK (fun i _ => (a,i)) (fun _ j => (b,j)))

def marginal (d : ℕ) (a : Bool) : Ker (Site d) →ₗ[ℝ] ℝ :=
  (channel 0 d).comp (liftK (fun i _ => (a,i)) (fun i _ => (a,i)))

def Φ (d : ℕ) (r : ℝ) : Ker (Site d) →ₗ[ℝ] ℝ :=
  block d r false false - (1/2:ℝ) • marginal d false - (2:ℝ) • marginal d true -
    price r • (block d 0 false false + block d 0 true true - (2:ℝ) • block d 0 false true)

theorem phi_eval (z : Ker (Site d)) :
    Φ d r z =
    noise r d (fun i j => z (false,i) (false,j)) -
    (1/2) * avg d (fun i => z (false,i) (false,i)) -
    2 * avg d (fun i => z (true,i) (true,i)) -
    price r * (noise 0 d (fun i j => z (false,i) (false,j)) +
               noise 0 d (fun i j => z (true,i) (true,j)) -
               2 * noise 0 d (fun i j => z (false,i) (true,j))) := by
  simp_rw [avg_as_noise]
  rfl

theorem phi_nonpos (hr : 0 ≤ r) (hl : r < 1)
    (f : Site d → ℝ) (hf : Binary f) : Φ d r (fun i j => f i*f j) ≤ 0 := by
  let a := fun x => f (false,x)
  let b := fun x => f (true,x)
  have ha : Binary a := fun _ => hf _
  have hb : Binary b := fun _ => hf _
  have e (i : Site d) : f i * f i = f i := by rcases hf i with h|h <;> simp [h]
  rw [phi_eval]
  simp_rw [e]
  rw [noise_ind d a a, noise_ind d b b, noise_ind d a b]
  have h := small_set hr hl ha _ (avg_range hb).1
  unfold bil a b at h
  dsimp [a,b]
  linarith

def standard (d : ℕ) : Ker (Site d) := fun i j => 1 + if i = j then 1 else 0

def cost (d : ℕ) (r : ℝ) : ℝ := -(Φ d r (standard d))

theorem cost_eq (d : ℕ) (r : ℝ) :
    cost d r = 4 - noise r d (fun x y => if x=y then 1 else 0) +
      2 * price r * ((2:ℝ)^d)⁻¹ := by
  rw [cost, phi_eval]
  simp only [standard, Prod.mk.injEq, true_and, Bool.false_eq_true, false_and,
    ite_true, ite_false, noise_add, noise_const, collision, avg_const]
  ring

theorem cost_bounds (hr : 0 ≤ r) (hl : r < 1) (h : price r ≤ (2:ℝ)^d) :
    0 < cost d r ∧ cost d r ≤ 6 := by
  let f := fun x y : Word d => if x=y then (1:ℝ) else 0
  have e : noise r d (fun _ _ => 0) ≤ noise r d f :=
    noise_mono hr hl.le fun _ _ => by unfold f; split <;> norm_num
  have g : noise r d f ≤ noise r d (fun _ _ => 1) :=
    noise_mono hr hl.le fun _ _ => by unfold f; split <;> norm_num
  rw [noise_const] at e g
  have hp : 0 ≤ price r * ((2:ℝ)^d)⁻¹ :=
    mul_nonneg (price_pos r).le (by positivity)
  have hm : price r * ((2:ℝ)^d)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact h
  rw [cost_eq]
  dsimp [f] at e g
  constructor <;> linarith
