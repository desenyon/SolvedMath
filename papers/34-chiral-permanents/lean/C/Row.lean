module
public import C.Tile
@[expose] public section
namespace Chir
open Finset

def total : (n : ℕ) → (Fin n → ℕ) → ℕ
| 0,_ => 0
| n+1,f => f 0 + total n (fun j => f j.succ)

theorem total_eq (n : ℕ) (f : Fin n → ℕ) : total n f = ∑ i, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Fin.sum_univ_succ]

def neg (z : ℤ) := decide (z < 0)
def sgn (b : Bool) : ℤ := if b then -1 else 1
def plus (z : ℤ) (b : Bool) := if b = neg z then z.natAbs else 0

theorem signed (z : ℤ) (b : Bool) :
    2 * (plus z b : ℤ) - z.natAbs = z * sgn b := by
  by_cases h : z < 0
  · cases b <;> simp [plus,neg,h,sgn,abs_of_neg h]; omega
  · cases b <;> simp [plus,neg,h,sgn,abs_of_nonneg (not_lt.mp h)]; omega

variable {r : ℕ}
def normrow (a : Fin r → ℤ) (c : ℤ) := c.natAbs + ∑ i, (a i).natAbs
def score (a : Fin r → ℤ) (c : ℤ) (u : Bits r) :=
  plus c false + ∑ i, plus (a i) (u i)
def row (a : Fin r → ℤ) (c : ℤ) (u : Bits r) : ℤ :=
  c + ∑ i, a i * sgn (u i)

theorem score_le (a : Fin r → ℤ) (c : ℤ) (u : Bits r) : score a c u ≤ normrow a c := by
  have h (z : ℤ) (b : Bool) : plus z b ≤ z.natAbs := by unfold plus; split <;> omega
  exact Nat.add_le_add (h _ _) (sum_le_sum fun i _ => h _ _)

theorem score_exact (a : Fin r → ℤ) (c : ℤ) (u : Bits r) :
    2 * (score a c u : ℤ) - normrow a c = row a c u := by
  simp only [score,normrow,row,Nat.cast_add,Nat.cast_sum,mul_add,mul_sum]
  rw [add_sub_add_comm,←sum_sub_distrib,signed]
  simp only [signed,sgn, Bool.false_eq_true,↓reduceIte,mul_one]

def high (a : Fin r → ℤ) (c : ℤ) (p : ℕ) : ℕ :=
  p * plus c false + total r (fun i => if a i = 0 then 0
    else (p &&& pick r i (neg (a i))) * (a i).natAbs)

def bump : ℕ := 64 * bound
def hop (a : Fin r → ℤ) (c : ℤ) (p : ℕ) :=
  (tile r bump + high a c p * 2 - p * (c.natAbs + total r fun i => (a i).natAbs)) &&&
      tile r (bound-1)

theorem distribute {J : Type} (s : Finset J) (q : J → Bits r → ℕ) :
    (∑ j ∈ s, box r (q j)) = box r (fun u => ∑ j ∈ s, q j u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [box_zero]
  | @insert j s hj ih => simp only [sum_insert hj,ih,box_add]

theorem high_box (a : Fin r → ℤ) (c : ℤ) {f : Bits r → ℕ} (hf : ∀ u, f u < bound) :
    high a c (box r f) = box r (fun u => f u * score a c u) := by
  unfold high score
  simp only [mul_add,mul_sum,box_add,total_eq]
  rw [box_mul,←distribute univ (fun i u => f u * plus (a i) (u i))]
  congr 1
  apply sum_congr rfl
  intro i _
  split
  next h => simp [h,plus,box_zero]
  next =>
    rw [gate hf,←box_mul]
    apply congrArg (box r)
    funext u
    simp [plus,ite_mul,mul_ite]

def lane (a : Fin r → ℤ) (c : ℤ) (u : Bits r) (v : ℕ) :=
    (bump + v * score a c u * 2 - v * normrow a c) % bound

theorem no_borrow (a : Fin r → ℤ) (c : ℤ) (h : normrow a c ≤ 64)
    {v : ℕ} (hv : v < bound) : v * normrow a c ≤ bump := by
  rw [bump,mul_comm]
  exact Nat.mul_le_mul h hv.le

theorem hop_box (a : Fin r → ℤ) (c : ℤ) (h : normrow a c ≤ 64)
    {f : Bits r → ℕ} (hf : ∀ u, f u < bound) :
    hop a c (box r f) = box r (fun u => lane a c u (f u)) := by
  rw [hop,high_box _ _ hf,total_eq,tile_box,←box_mul,←box_mul,←box_add,
    ←box_sub (fun u => bump + f u * score a c u * 2) (fun u => f u * (c.natAbs + ∑ i, (a i).natAbs)) (fun u => le_trans (no_borrow a c h (hf u)) (Nat.le_add_right ..))]
  apply clip
  intro u
  have g : f u * score a c u ≤ bump :=
    le_trans (Nat.mul_le_mul_left _ (score_le a c u)) (no_borrow a c h (hf u))
  have : 3 * bump < base := by decide
  omega

theorem lane_val (a : Fin r → ℤ) (c : ℤ) (h : normrow a c ≤ 64)
    (u : Bits r) {v : ℕ} (hv : v < bound) :
    (lane a c u v : Resid) = (v : Resid) * (row a c u : Resid) := by
  have b : (bump : Resid) = 0 := by rw [bump,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  rw [lane,ZMod.natCast_mod,Nat.cast_sub (le_trans (no_borrow a c h hv) (Nat.le_add_right ..)),
    ←score_exact]
  push_cast
  rw [b]
  ring
end Chir
