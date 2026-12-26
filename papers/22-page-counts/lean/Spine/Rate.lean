module
public import Spine.Layers
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace Spine
variable {d n a t : ℕ}

theorem batch (ht : t ≤ box d n) (r m q v : ℕ)
    (hr : r ≤ box d n) (hv : v ≤ box d n)
    (he : r + m * t = q * box d n + v) :
    q * prof d (box d n) + prof d v ≤ prof d r + m * prof d t := by
  induction m generalizing r q v with
  | zero =>
    rw [zero_mul,add_zero] at he ⊢
    cases q with
    | zero => simp at he; simp [he]
    | succ q =>
      rw [Nat.succ_mul] at he ⊢
      have h : q * box d n = 0 := by omega
      have hq : q=0 := (Nat.mul_eq_zero.mp h).resolve_right (box_pos ..).ne'
      rw [hq,zero_mul] at he ⊢
      rw [show v=0 by omega,prof_zero, show r = box d n by omega]
      omega
  | succ m ih =>
    rw [Nat.succ_mul] at he ⊢
    have h := transfer d n r t hr ht
    by_cases e : r+t ≤ box d n
    · rw [min_eq_left e,Nat.sub_eq_zero_of_le e,prof_zero] at h
      have g := ih (r+t) q v e hv (by omega)
      omega
    · rw [min_eq_right (by omega)] at h
      cases q with
      | zero => rw [zero_mul] at he; omega
      | succ q =>
        rw [Nat.succ_mul] at he ⊢
        have g := ih (r+t-box d n) q v (by omega) hv (by omega)
        omega

theorem rate (hd : 0 < d) (ht : t ≤ box d n) :
    t * cost d n ≤ box d n * prof d t := by
  have h := batch ht 0 (box d n) t 0 (Nat.zero_le _) (Nat.zero_le _) (by ring)
  simpa only [prof_zero,prof_closed hd,zero_add,add_zero] using h

theorem cube_box (hd : 0 < d) (ha : 0 < a) :
    box d (idx d a 0) = a^d := by rw [box_eq ha hd]; simp [vol]
theorem cube_cost (hd : 0 < d) (ha : 0 < a) :
    cost d (idx d a 0) = d*a^(d-1) := by rw [cost_eq ha hd]; simp [area]
theorem cube_prof (hd : 0 < d) (ha : 0 < a) :
    prof d (a^d) = d*a^(d-1) := by
  rw [← cube_box hd ha,prof_closed hd,cube_cost hd ha]
theorem cube_rate (hd : 0 < d) (ha : 0 < a) (ht : t ≤ a^d) :
    d*t ≤ a * prof d t := by
  rw [← cube_box hd ha] at ht
  have h := rate hd ht
  rw [cube_box hd ha,cube_cost hd ha,← Nat.sub_add_cancel hd] at h
  rw [pow_succ, Nat.add_sub_cancel, Nat.sub_add_cancel hd] at h
  apply le_of_mul_le_mul_right _ (show 0 < a^(d-1) by positivity)
  convert h using 1 <;> ring

def gain (d m : ℕ) : ℤ := (m:ℤ) - prof d m

theorem gain_pair {x y : ℕ} (hx : x ≤ box d n) (hy : y ≤ box d n)
    (h : box d n ≤ x+y) :
    gain d x + gain d y ≤ gain d (box d n) + gain d (x+y-box d n) := by
  have g := transfer d n x y hx hy
  rw [min_eq_right h] at g
  unfold gain
  omega

theorem gain_cube (hd : 0 < d) (ht : t ≤ d^d) : gain d t ≤ 0 := by
  have h := le_of_mul_le_mul_left (cube_rate hd hd ht) hd
  unfold gain; omega

theorem gain_add (a : ℕ) (ha : 0 < a) (ht : t ≤ a^d) :
    gain (d+1) (a^(d+1)+t) =
      gain (d+1) (a^(d+1)) + gain d t := by
  have hd : 0 < d+1 := by omega
  unfold gain
  rw [← cube_box hd ha,prof_step (show t ≤ face (d+1) (idx (d+1) a 0) by
    rw [face_eq ha hd]; simpa [vol] using ht),prof_closed hd]
  omega

def threshold : ℕ → ℕ
  | 0 => 1
  | d+1 => (d+1)^(d+1) + threshold d

theorem threshold_le (d : ℕ) : threshold d ≤ (d+1)^d := by
  induction d with
  | zero => simp [threshold]
  | succ d ih =>
    rw [threshold]
    calc
      _ ≤ (d+1)^(d+1) + (d+1)^d := Nat.add_le_add_left ih _
      _ = (d+2)*(d+1)^d := by rw [pow_succ]; ring
      _ ≤ (d+2)*(d+2)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by rw [pow_succ]; ring

theorem gain_base (d : ℕ) (hd : 0 < d) : gain d (d^d) = 0 := by
  unfold gain
  rw [cube_prof hd hd,← pow_succ',Nat.sub_add_cancel hd]; omega

theorem threshold_min (d : ℕ) (h : 0 < gain d t) : threshold d ≤ t := by
  induction d generalizing t with
  | zero =>
    by_contra! he
    simp only [threshold] at he
    simp [show t = 0 by omega,gain] at h
  | succ d ih =>
    rw [threshold]
    by_contra! he
    have hd : 0 < d+1 := by omega
    have hlt : (d+1)^(d+1) < t := lt_of_not_ge fun hh => (gain_cube hd hh).not_gt h
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hlt.le
    rw [gain_add _ hd (show u ≤ (d+1)^d by have := threshold_le d; omega),gain_base _ hd,zero_add] at h
    have := ih h
    omega
