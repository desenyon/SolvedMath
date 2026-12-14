/- Statement targets for paper 04. Only the challenge contains proof holes.
   See SolvedMath/Coincidences.lean for the proofs, and README.md for scope. -/
import Std

namespace SolvedMath.Coincidences

def hit (n : Nat) : Bool :=
  if n % 3 = 0 then decide (n = 0)
  else if n % 3 = 1 then hit (n / 3) else hit (2 * (n / 3) + 1)
termination_by n
decreasing_by all_goals omega

def marked (n : Nat) : Prop := ∃ m, 0 < m ∧ n = 3*m ∧ hit m = true

theorem next_hit (n : Nat) : hit (3*n+1) = hit n := by sorry

theorem arbitrarily_large (N : Nat) : ∃ n, N < n ∧ hit n = true := by sorry

theorem infinitely_many (N : Nat) : ∃ n, N < n ∧ marked n := by sorry

def count (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => count f n + if f n then 1 else 0

theorem progression_bound (d : Nat) : ∀ a b : Nat, a % 3 ≠ 0 →
    count (fun x => hit (a*x+b)) (3^d) + 1 ≤ 2^(d+1) := by sorry

theorem sparse (d : Nat) : count hit (3^d) + 1 ≤ 2^(d+1) := by sorry

theorem sparse_up_to {N d : Nat} (h : N ≤ 3^d) :
    count hit N + 1 ≤ 2^(d+1) := by sorry

theorem empty_interval (g : Nat) :
    ∃ i, ∀ n, i ≤ n → n < i+g → hit n = false := by sorry

theorem unbounded_gaps (g : Nat) :
    ∃ a b, marked a ∧ marked b ∧ a+g < b ∧
      ∀ x, a < x → x < b → ¬ marked x := by sorry

def bit (seed : Bool) (m : Nat) : Bool :=
  if m % 3 = 0 then (if m = 0 then true else seed)
  else if m % 3 = 1 then !(bit seed (m / 3)) else !(bit seed (2 * (m / 3) + 1))
termination_by m
decreasing_by all_goals omega

theorem same_bits (m : Nat) : bit true m = bit false m ↔ hit m = true := by sorry

def row (seed : Bool) (i : Nat) : Nat :=
  7*i + 1 + (if i = 0 then (if seed then 7 else 8)
    else if i%3 = 0 then 6 + (bit seed (i/3)).toNat
    else if seed then 6 else 7)

theorem row_equal (i : Nat) : row true i = row false i ↔ marked i := by sorry

theorem row_gaps (g : Nat) :
    ∃ a b, row true a = row false a ∧ row true b = row false b ∧
    a+g < b ∧ ∀ x, a < x → x < b → row true x ≠ row false x := by sorry

def coincide (i : Nat) : Bool := decide (row true i = row false i)

theorem count_triples (n : Nat) : count coincide (3*n) ≤ count hit n := by sorry

theorem row_sparse {N d : Nat} (h : N ≤ 3^d) :
    count coincide (3*N)+1 ≤ 2^(d+1) := by sorry

end SolvedMath.Coincidences
