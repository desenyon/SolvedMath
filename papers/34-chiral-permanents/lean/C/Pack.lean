module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace Chir
abbrev Bits (r : ℕ) := Fin r → Bool
def span (r : ℕ) := 180 * 2^r
def base : ℕ := 2^180
def bound : ℕ := 2^160
def box : (r : ℕ) → (Bits r → ℕ) → ℕ
| 0,f => f Fin.elim0
| r+1,f => box r (fun u => f (Fin.cons false u)) +
    2^span r * box r (fun u => f (Fin.cons true u))

variable {r : ℕ}
theorem box_add (f g : Bits r → ℕ) :
    box r (fun u => f u + g u) = box r f + box r g := by
  induction r with
  | zero => rfl
  | succ r ih => rw [box,box,box,ih,ih]; ring

theorem box_mul (f : Bits r → ℕ) (c : ℕ) :
    box r (fun u => f u * c) = box r f * c := by
  induction r with
  | zero => rfl
  | succ r ih => rw [box,box,ih,ih]; ring

theorem box_zero (r : ℕ) : box r (fun _ => 0) = 0 := by
  simpa only [Nat.mul_zero] using box_mul (r:=r) (fun _ => 1) 0

theorem box_sub (f g : Bits r → ℕ) (h : ∀ u, g u ≤ f u) :
    box r (fun u => f u - g u) = box r f - box r g := by
  have e := box_add (fun u => f u - g u) g
  simp only [Nat.sub_add_cancel (h _)] at e
  exact (Nat.sub_eq_of_eq_add e).symm

theorem box_lt {f : Bits r → ℕ} (h : ∀ u, f u < base) : box r f < 2^span r := by
  induction r with
  | zero => simpa [box,span,base] using h Fin.elim0
  | succ r ih =>
    rw [box,show span (r+1) = span r + span r by simp [span,pow_succ];ring,pow_add]
    have l := ih (f:=fun u => f (Fin.cons false u)) fun _ => h _
    have g := ih (f:=fun u => f (Fin.cons true u)) fun _ => h _
    have := Nat.mul_le_mul_left (2^span r) g
    rw [Nat.mul_succ] at this
    omega

theorem join_and {n a b : ℕ} (c d : ℕ) (ha : a < 2^n) (hb : b < 2^n) :
    ((a + 2^n*c) &&& (b + 2^n*d)) = (a &&& b) + 2^n*(c &&& d) := by
  rw [← Nat.mod_add_div ((_+_ : ℕ) &&& _) (2^n), Nat.and_mod_two_pow, Nat.and_div_two_pow]
  have hn : 0 < 2^n := Nat.pow_pos (by decide)
  simp only [Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hn,
    Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb,zero_add]

theorem box_and {f g : Bits r → ℕ} (h : ∀ u, f u < base) (k : ∀ u, g u < base) :
    box r f &&& box r g = box r (fun u => f u &&& g u) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [box,box,box,join_and _ _ (box_lt fun _ => h _) (box_lt fun _ => k _),
        ih (fun _ => h _) (fun _ => k _), ih (fun _ => h _) (fun _ => k _)]

end Chir
