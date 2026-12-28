module
public import N.Windows

@[expose] public section
namespace Gap

theorem decays (a h : ℕ) : h*a^h ≤ a*(a+1)^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ,pow_succ]
    have g := Nat.pow_le_pow_left (Nat.le_succ a) h
    linarith [Nat.mul_le_mul_left a ih,Nat.mul_le_mul_left a g]

theorem discount {d m X h : ℕ} (q : 2 ≤ X) (l : d*m*(2*d+1)*X ≤ h) :
    d*m*((X-1)^h+2*d) ≤ X^h := by
  let a := X-1
  have u : 0 < a := by unfold a;omega
  have t : 1 ≤ a^h := Nat.pow_pos u
  have b : (X-1)^h+2*d ≤ (2*d+1)*a^h := by
    change a^h + 2*d ≤ _
    nlinarith
  have z := decays a h
  rw [show a+1=X by unfold a;omega] at z
  apply le_of_mul_le_mul_left _ (show 0 < X by omega)
  calc
    _ ≤ X*(d*m*((2*d+1)*a^h)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b)
    _ = d*m*(2*d+1)*X*a^h := by ring
    _ ≤ h*a^h := Nat.mul_le_mul_right _ l
    _ ≤ a*X^h := z
    _ ≤ X*X^h := Nat.mul_le_mul_right _ (show a ≤ X by unfold a;omega)

theorem compare {d m N e D k : ℕ} (p : 1 ≤ d) (u : 1 ≤ m)
    (a : d*D ≤ N+2*d) (b : N ≤ e+k) (c : d*m*(e+2*d) ≤ N) :
    (d*m-1)*D ≤ m*k := by
  have h : 1 ≤ d*m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < d from p)
  calc
    _ = (d*m-1)*(d*D) := by ring
    _ ≤ (d*m-1)*(N+2*d) := Nat.mul_le_mul_left _ a
    _ ≤ d*(m*k) := by
      have z : d*m-1+1=d*m := by omega
      linarith [Nat.mul_le_mul_right (N+2*d) z.le, Nat.mul_le_mul_left (d*m) b]
