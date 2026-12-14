/- Statement targets for paper 02. Only the challenge contains proof holes.
   See SolvedMath/Valuation.lean for the proofs, and README.md for scope. -/
import Std

namespace SolvedMath.Valuation

def phase (n : Nat) : Fin 16 := ⟨n % 16, by omega⟩

theorem phase_succ (n : Nat) : phase (n+1) = phase n + 1 := by sorry

def c2 (j : Nat) := (j * (j-1) / 2)^2

def c3 (j : Nat) := c2 j * (j-2)^2

theorem inverse_data :
    3*11%16 = 1 ∧ 15*14%16 = 2 ∧ 315*3%16 = 17%16 ∧
      ∀ j : Fin 16, ((2*j.val+1)^2)^2 % 16 = 1 := by sorry

structure Memory where
  r : Nat
  r1 : Nat
  r2 : Nat
  r3 : Nat
  h1 : Nat
  s1 : Nat
  s2 : Nat
  s3 : Nat
  deriving DecidableEq, Repr

def start : Memory := ⟨1,0,0,0,0,0,0,0⟩

def step (col : Fin 16) (x : Memory) : Memory :=
  let j := col.val
  let t := x.r + 2*j^2*x.r1
  let h := ((2*j+1)^2 *
    (15*j*(j+1)*t + j^2*x.h1 + 2*(c2 j%16)*x.r2 +
     (c2 j*(5*14*x.r2 + 11*x.s2) + c3 j*(7*3*x.r3 + 14*x.s3))%16)) % 16
  let s := (t + 4*h) % 16
  let r := (h + 15*(j*x.r + (j+15)*j^2*11*x.r1 +
            (4*j+2)*((c2 j*(14*x.r2) + c3 j*(3*x.r3))%16))) % 16
  ⟨r,x.r,x.r1,x.r2,h,s,x.s1,x.s2⟩

def states : Nat → Memory
  | 0 => start
  | n+1 => step (phase n) (states n)

def rowR (i : Fin 16) : Nat := [1,0,12,15,9,8,0,7,9,0,12,15,9,8,0,15].getD i.val 0

def rowH (i : Fin 16) : Nat := [0,12,3,8,12,4,3,4,8,4,3,0,4,12,11,12].getD i.val 0

def rowS (i : Fin 16) : Nat := [1,2,8,7,9,10,12,7,9,2,8,7,9,10,12,15].getD i.val 0

def delta (i : Nat) : Nat := [0,1,3,0,0,1,2,0].getD (i%8) 0

def column (j : Fin 16) : Memory :=
  ⟨rowR j, rowR (j+15), rowR (j+14), rowR (j+13),
   rowH (j+15), rowS (j+15), rowS (j+14), rowS (j+13)⟩

theorem table_transition : ∀ j : Fin 16, step j (column j) = column (j+1) := by sorry

theorem memory_agrees (n : Nat) (hn : 3 ≤ n) : states n = column (phase n) := by sorry

theorem residues (i : Nat) :
    (states i).r = rowR (phase i) ∧
    (states (i+1)).h1 = rowH (phase i) ∧
    (states (i+1)).s1 = rowS (phase i) := by sorry

def Exact (x d : Nat) : Prop := ∃ a, a % 2 = 1 ∧ x = 2^d * a

theorem odd_mul {a b : Nat} (ha : a%2 = 1) (hb : b%2 = 1) :
    (a*b)%2 = 1 := by sorry

theorem exact_iff (x d : Nat) : Exact x d ↔ x % 2^(d+1) = 2^d := by sorry

theorem exact_product {x y d e : Nat} (hx : Exact x d) (hy : Exact y e) :
    Exact (x*y) (d+e) := by sorry

theorem cancel_odd {b : Nat} (hb : b%2 = 1) (d x : Nat) :
    Exact (x*b) d → Exact x d := by sorry

theorem transfer {x y d : Nat} (h : Exact x d) (hd : d < 4) (e : y%16 = x%16) :
    Exact y d := by sorry

theorem normalized (i : Nat) : Exact (states (i+1)).s1 (delta i) ∧ delta i < 4 := by sorry

def fac : Nat → Nat
  | 0 => 1
  | i+1 => (i+1)*fac i

def oddPart : Nat → Nat
  | 0 => 1
  | i+1 => (2*i+1)*oddPart i

theorem fac_positive (i : Nat) : 0 < fac i := by sorry

theorem oddPart_odd (i : Nat) : oddPart i % 2 = 1 := by sorry

theorem factorial_split (i : Nat) : fac (2*i) = fac i * 2^i * oddPart i := by sorry

theorem quotient_exact (i : Nat) :
    Exact ((fac (2*i+1) / fac i)^2) (2*i) := by sorry

def EvenInput (i A : Nat) : Prop :=
  ∃ a b, b%2 = 1 ∧ a%16 = ((states (i+1)).s1*b)%16 ∧
    A*b = (fac (2*i+1) / fac i)^2 * a

theorem even_index (i A : Nat) (h : EvenInput i A) :
    Exact A (2*i + delta i) := by sorry

def ones (n : Nat) : Nat :=
  if n = 0 then 0 else n%2 + ones (n/2)
termination_by n
decreasing_by omega

theorem ones_even (n : Nat) : ones (2*n) = ones n := by sorry

theorem ones_odd (n : Nat) : ones (2*n+1) = 1 + ones n := by sorry

theorem factorial_exact (n : Nat) : Exact (fac n) (n - ones n) ∧ ones n ≤ n := by sorry

def sum (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k+1 => sum k f + f k

def bin : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => bin n k + bin n (k+1)

theorem bin_zero (n : Nat) : bin n 0 = 1 := by sorry

theorem bin_above (n k : Nat) (h : n < k) : bin n k = 0 := by sorry

theorem bin_symm (a b : Nat) : bin (a+b) a = bin (a+b) b := by sorry

theorem central_even (j : Nat) (h : j>0) : bin (2*j) j % 2 = 0 := by sorry

theorem prefix_pascal (m n : Nat) :
    sum (n+1) (bin (m+1)) = sum (n+1) (bin m) + sum n (bin m) := by sorry

theorem full_bin (n : Nat) : sum (n+1) (bin n) = 2^n := by sorry

theorem split_pairs (m : Nat) (f : Nat → Nat) :
    1 + sum m (fun j => f (2*j+1) + f (2*j+2)) + f 0 =
      1 + sum (2*m+1) f := by sorry

theorem positive_even_sum (m : Nat) :
    sum (m+1) (fun j => bin (2*(m+1)) (2*j+2)) % 2 = 1 := by sorry

theorem sum_mod {f g : Nat → Nat} (n : Nat) (h : ∀ j, j < n → f j % 2 = g j % 2) :
    sum n f % 2 = sum n g % 2 := by sorry

def SecantInput (E : Nat → Nat) : Prop :=
  E 0 = 1 ∧ ∀ m, E (m+1) % 2 =
    sum (m+1) (fun j => bin (2*(m+1)) (2*j+2) * E (m-j)) % 2

theorem secant_odd {E : Nat → Nat} (he : SecantInput E) (n : Nat) : E n % 2 = 1 := by sorry

def convolution (E : Nat → Nat) (i : Nat) :=
  sum (i+1) (fun j =>
    bin (2*i) (2*j) * bin (2*j) j * E (i-j) * (states j).r)

theorem convolution_odd {E : Nat → Nat} (h : SecantInput E) (i : Nat) :
    convolution E i % 2 = 1 := by sorry

def OddInput (E : Nat → Nat) (i A : Nat) : Prop :=
  ∃ m b, b%2 = 1 ∧ A*b = fac (2*i)*m ∧ m%2 = (convolution E i * b)%2

theorem odd_index {E : Nat → Nat} (he : SecantInput E) (i A : Nat)
    (h : OddInput E i A) : Exact A (2*i - ones i) := by sorry

theorem ones_positive (n : Nat) (hn : n > 0) : 1 ≤ ones n := by sorry

theorem single_bit (n : Nat) : ones n = 1 ↔ ∃ e : Nat, n = 2^e := by sorry

theorem strip {y d e : Nat} (hy : Exact y d) (he : e ≤ d) :
    2^e ∣ y ∧ ((y / 2^e) % 2 = 1 ↔ d = e) := by sorry

theorem exceptional (i : Nat) :
    ones (i+1) + delta i = 1 ↔
      2*i+2 = 2 ∨ (8 ≤ 2*i+2 ∧ ∃ e : Nat, 2*i+2 = 2^e) := by sorry

structure CoefficientData (A E : Nat → Nat) : Prop where
  initial : A 0 = 1
  secant : SecantInput E
  odd : ∀ i, OddInput E i (A (2*i+1))
  even : ∀ i, EvenInput i (A (2*i+2))

theorem diagonal {A E : Nat → Nat} (h : CoefficientData A E) (i : Nat) :
    Exact (A (2*i+1)) (2*i - ones i) ∧ Exact (A (2*i+2)) (2*i + delta i) := by sorry

theorem divisibility {A E : Nat → Nat} (h : CoefficientData A E) (n : Nat) :
    2^(n-ones n) ∣ 2*A n ∧
      ((2*A n / 2^(n-ones n))%2 = 1 ↔ n = 2 ∨ (8 ≤ n ∧ ∃ e : Nat, n = 2^e)) := by sorry

def falling (i : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => falling i k * (i-k)

def coeff (i k : Nat) := (falling i k)^2 / 4

theorem even_pair (i : Nat) : 2 ∣ i * (i-1) := by sorry

theorem first_coefficients (i : Nat) :
    coeff i 2 = c2 i ∧ coeff i 3 = c3 i := by sorry

theorem four_factors (i : Nat) : 8 ∣ falling i 4 := by sorry

theorem long_factors (i k : Nat) (hk : 4 ≤ k) : 8 ∣ falling i k := by sorry

theorem tail_vanishes (i k : Nat) (hk : 4 ≤ k) : 16 ∣ coeff i k := by sorry

theorem square_mod (a : Nat) : a^2 % 16 = (a%8)^2 % 16 := by sorry

theorem coeff_period (i : Nat) :
    coeff i 2 % 16 = c2 (phase i).val % 16 ∧
    coeff i 3 % 16 = c3 (phase i).val % 16 := by sorry

def weighted (i : Nat) (f : Nat → Nat) :=
  sum (i-1) (fun j => coeff i (j+2) * f (j+2))

theorem weighted_mod (i : Nat) (f : Nat → Nat) :
    weighted i f % 16 =
      (c2 (phase i).val * f 2 + c3 (phase i).val * f 3) % 16 := by sorry

def fullStep (i : Nat) (x : Memory) (tailH tailR : Nat → Nat) : Memory :=
  let j := (phase i).val
  let t := x.r + 2*j^2*x.r1
  let sumH := weighted i (fun k =>
    if k = 2 then 5*14*x.r2 + 11*x.s2
    else if k = 3 then 7*3*x.r3 + 14*x.s3 else tailH k)
  let sumR := weighted i (fun k =>
    if k = 2 then 14*x.r2 else if k = 3 then 3*x.r3 else tailR k)
  let h := ((2*j+1)^2 *
    (15*j*(j+1)*t + j^2*x.h1 + 2*(coeff i 2%16)*x.r2 + sumH%16)) % 16
  let s := (t + 4*h) % 16
  let r := (h + 15*(j*x.r + (j+15)*j^2*11*x.r1 + (4*j+2)*(sumR%16))) % 16
  ⟨r,x.r,x.r1,x.r2,h,s,x.s1,x.s2⟩

theorem fullStep_eq (i : Nat) (x : Memory) (a b : Nat → Nat) :
    fullStep i x a b = step (phase i) x := by sorry

theorem unique_states (X : Nat → Memory) (init : X 0 = start)
    (recurrence : ∀ i, ∃ a b, X (i+1) = fullStep i (X i) a b) (i : Nat) :
    X i = states i := by sorry

def nextRow (n : Nat) (previous : Nat → Nat) : Nat → Nat
  | 0 => 0
  | 1 => previous n
  | k+2 => nextRow n previous (k+1) + (n-1) * previous (n+1-(k+2))

def triangle : Nat → Nat → Nat
  | 0 => fun k => if k = 0 then 1 else 0
  | n+1 => nextRow n (triangle n)

def kurkov (n : Nat) : Nat := triangle n n

theorem first_entries :
    [kurkov 0, kurkov 1, kurkov 2, kurkov 3, kurkov 4, kurkov 5,
     kurkov 6, kurkov 7, kurkov 8, kurkov 9] =
    [1, 1, 1, 2, 8, 56, 640, 10960, 264640, 8581760] := by sorry

theorem boundaries (i : Nat) :
    triangle (i+2) 1 = kurkov (i+1) ∧ triangle (i+2) (i+1) = kurkov (i+2) := by sorry

def numerator (i j : Nat) : Nat := triangle (i+j+2) (i+1)

theorem folded_rows (i j : Nat) :
    numerator (i+1) j * fac (i+j) =
      numerator i (j+1) * fac (i+j) + numerator j i * fac (i+j+1) := by sorry

structure Identifications (E : Nat → Nat) (X : Nat → Memory) : Prop where
  init : X 0 = start
  rec_step : ∀ i, ∃ a b, X (i+1) = fullStep i (X i) a b
  secant : SecantInput E
  even_coeff : ∀ i, ∃ a b, b%2 = 1 ∧ a%16 = ((X (i+1)).s1*b)%16 ∧
    kurkov (2*i+2)*b = (fac (2*i+1) / fac i)^2 * a
  odd_coeff : ∀ i, ∃ m b, b%2 = 1 ∧ kurkov (2*i+1)*b = fac (2*i)*m ∧
    m%2 = (sum (i+1) (fun j =>
      bin (2*i) (2*j) * bin (2*j) j * E (i-j) * (X j).r) * b)%2

theorem coefficient_bridge {E : Nat → Nat} {X : Nat → Memory} (h : Identifications E X) :
    CoefficientData kurkov E := by sorry

theorem kurkov_conditional {E : Nat → Nat} {X : Nat → Memory} (h : Identifications E X) :
    (∀ i, Exact (kurkov (2*i+1)) (2*i - ones i) ∧
      Exact (kurkov (2*i+2)) (2*i + delta i)) ∧
    (∀ n, 2^(n-ones n) ∣ 2*kurkov n ∧
      ((2*kurkov n / 2^(n-ones n))%2 = 1 ↔
        n = 2 ∨ (8 ≤ n ∧ ∃ e : Nat, n = 2^e))) := by sorry

end SolvedMath.Valuation
