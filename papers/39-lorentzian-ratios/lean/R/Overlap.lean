module
public import R.Noise

@[expose] public section
noncomputable section
namespace Ratios
variable {d : ℕ}

def spin (b : Bool) : ℝ := if b then 1 else -1
def overlap (x y : Word d) : ℝ := ∑ i, spin (x i) * spin (y i)

theorem overlap_sym (x y : Word d) : overlap x y = overlap y x := by
  unfold overlap; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem overlap_self (x : Word d) : overlap x x = d := by
  have e (b : Bool) : spin b * spin b = 1 := by cases b <;> norm_num [spin]
  simp [overlap, e]

theorem overlap_le (x y : Word d) : overlap x y ≤ (d:ℝ) := by
  rw [← overlap_self x]
  unfold overlap
  exact Finset.sum_le_sum fun i _ => by cases hx : x i <;> cases hy : y i <;> norm_num [spin]

theorem overlap_cons (x y : Word d) (a b : Bool) :
    overlap (headBit a x) (headBit b y) = spin a * spin b + overlap x y := by
  rw [overlap,Fin.sum_univ_succ]
  simp only [headBit, Fin.cons_zero, Fin.cons_succ, overlap]

theorem overlap_mean (r : ℝ) (d : ℕ) :
    noise r d (fun x y => overlap x y) = d * r := by
  induction d with
  | zero => simp [noise, overlap]
  | succ d ih =>
    rw [noise]
    simp only [overlap_cons, noise_add, noise_const, ih, spin, Bool.false_eq_true, ite_false,
      ite_true, Nat.cast_add, Nat.cast_one]
    ring

theorem overlap_second (d : ℕ) :
    noise 0 d (fun x y => overlap x y ^ 2) = d := by
  induction d with
  | zero => simp [noise, overlap]
  | succ d ih =>
    rw [noise]
    have e (x y : Word d) (a b : Bool) :
        overlap (headBit a x) (headBit b y)^2 =
          1 + (2 * spin a * spin b) * overlap x y + overlap x y ^ 2 := by
      rw [overlap_cons]
      cases a <;> cases b <;> simp [spin] <;> ring
    simp only [e,noise_add,noise_const,noise_mul,overlap_mean,ih, Nat.cast_add, Nat.cast_one]
    ring

def bias (r : ℝ) (x y : Word d) : ℝ := (r/d) * overlap x y

theorem bias_le {r : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (x y : Word d) :
    bias r x y ≤ r := by
  have h : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [bias, div_mul_eq_mul_div, div_le_iff₀ h]
  exact mul_le_mul_of_nonneg_left (overlap_le x y) hr

theorem bias_mean (u r : ℝ) (hd : 0 < d) :
    noise u d (fun x y => bias r x y) = r*u := by
  simp only [bias,noise_mul,overlap_mean]
  have h : 0 < (d:ℝ) := by exact_mod_cast hd
  field_simp

theorem bias_var (r : ℝ) (hd : 0 < d) :
    noise 0 d (fun x y => bias r x y ^ 2) = r^2/d := by
  simp only [bias,mul_pow,noise_mul,overlap_second]
  have h : 0 < (d:ℝ) := by exact_mod_cast hd
  field_simp
