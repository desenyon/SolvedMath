module
public import M.Edges

@[expose] public section
noncomputable section
namespace Modulus.Cert
open Real

def ein (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => ein x n + -(-x)^(n+1)/((n+1).factorial * (n+1:ℚ))

theorem ein_eq (x : ℚ) (n : ℕ) : (ein x n:ℝ) = partialEin n x := by
  induction n with
  | zero => simp [ein,partialEin]
  | succ n ih =>
    rw [ein,Rat.cast_add,ih]; unfold partialEin; rw [Finset.sum_range_succ]
    push_cast
    rfl

structure Anchor where
  x : ℚ
  el : ℚ
  eu : ℚ
  lx : ℚ
  dl : ℚ
  du : ℚ
  lr : ℚ

namespace Anchor
variable (A : Anchor)

def b := 1/(A.x*(1+A.x))
def zl := A.x/(1+A.x)*A.el
def zu := A.x/(1+A.x)*A.eu
def ml := 2*A.zl*(1-A.zu)*(A.x-A.du)
def mu := 2*A.zu*(1-A.zl)*(A.x-A.dl)
def floorPhi := A.lx+A.x*(1-A.eu)-5773/10000+ein A.b 35
def floorO := 2*(A.floorPhi - (1-A.zl)*(A.x-A.dl))
def floorPay (s : ℚ) := A.floorO + min (A.ml*(s-A.lr)) (A.mu*(s-A.lr))

abbrev Valid :=
  0 < A.x ∧ A.b ≤ 8 ∧ Encloses (-A.b) A.el A.eu ∧ Below A.x A.lx ∧
  LogBox (1+A.x) A.dl A.du ∧ 0 ≤ A.zl ∧ A.zu < 1 ∧ A.du ≤ A.x ∧
  Above (A.zu/(1-A.zu)) A.lr

theorem beta_cast : (A.b:ℝ) = beta A.x := by
  unfold b beta; push_cast; rfl

theorem damp_box (h : A.Valid) : (A.el:ℝ) ≤ damp A.x ∧ damp A.x ≤ (A.eu:ℝ) := by
  have he := exp_enclose h.2.2.1
  rw [Rat.cast_neg,A.beta_cast] at he
  exact he

theorem tilt_box (h : A.Valid) : (A.zl:ℝ) ≤ tilt A.x ∧ tilt A.x ≤ (A.zu:ℝ) := by
  have he := A.damp_box h
  have hx : (0:ℝ) < A.x := by exact_mod_cast h.1
  unfold zl zu tilt
  push_cast
  exact ⟨mul_le_mul_of_nonneg_left he.1 (by positivity),mul_le_mul_of_nonneg_left he.2 (by positivity)⟩

theorem cost_box (h : A.Valid) :
    (A.x:ℝ)-A.du ≤ cost A.x ∧ cost A.x ≤ (A.x:ℝ)-A.dl := by
  have he := log_box h.2.2.2.2.1
  push_cast at he
  unfold cost
  constructor <;> linarith

theorem phi_le (h : A.Valid) : (A.floorPhi:ℝ) ≤ phi A.x := by
  have hx : (0:ℝ) < A.x := by exact_mod_cast h.1
  have hb : beta A.x ≤ 8 := by rw [←A.beta_cast]; exact_mod_cast h.2.1
  have ht := tail_correction (beta_pos hx) hb
  have he : log (beta A.x) = -(log A.x + log (1+(A.x:ℝ))) := by
    rw [beta,one_div,log_inv,log_mul hx.ne' (by positivity)]
  rw [he] at ht
  have hl := below h.2.2.2.1
  have hk := mul_le_mul_of_nonneg_left (A.damp_box h).2 hx.le
  unfold floorPhi phi
  push_cast
  rw [ein_eq,A.beta_cast]
  linarith

end Anchor
end Modulus.Cert
