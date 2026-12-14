import Std

/-!
# A residue certificate for the 2-adic valuation of Kurkov's diagonal

This file defines the actual modified triangle and proves its folded-row
and boundary identities. It verifies reduction of the full modular recurrence,
the sixteen transitions and induction for every index. It proves Legendre's
formula at two, the parity argument for the secant coefficients given their
recurrence, and the valuation and divisibility deductions of Sections 1 and 5.

Theorem kurkov_conditional requires the explicitly named Identifications.
The missing link is the formal power-series argument of Sections 2–3,
including integrality in the localization at two and the identification
of the residues and rational coefficient formulas for this triangle.
The claims for the original diagonal therefore remain conditional in Lean.
The modular recurrence is defined and its certificate proved independently.
-/

namespace SolvedMath.Valuation

/-- Row number modulo 16. -/
def phase (n : Nat) : Fin 16 := ⟨n % 16, by omega⟩

theorem phase_succ (n : Nat) : phase (n+1) = phase n + 1 := by
  apply Fin.ext
  change (n+1)%16 = (n%16+1)%16
  omega

/-- Coefficients C(i,2) and C(i,3), evaluated at a residue representative. -/
def c2 (j : Nat) := (j * (j-1) / 2)^2
def c3 (j : Nat) := c2 j * (j-2)^2

/-- The three listed tangent residues have the prescribed odd denominators.
The square of each odd square is 1 modulo 16, making that square its own inverse. -/
theorem inverse_data :
    3*11%16 = 1 ∧ 15*14%16 = 2 ∧ 315*3%16 = 17%16 ∧
      ∀ j : Fin 16, ((2*j.val+1)^2)^2 % 16 = 1 := by decide

/-- The data at the start of step i. For example s2 stores s_(i-2). -/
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

/-- Initial state with zero padding for all negative subscripts. -/
def start : Memory := ⟨1,0,0,0,0,0,0,0⟩

/-- One step of the normalized recurrence modulo 16. Multiplication by 15
is negation, multiplication by 11 divides by three, and j+15 represents j−1.
The first product multiplying the h numerator inverts the odd square. -/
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

/-- State just before column n is evaluated. -/
def states : Nat → Memory
  | 0 => start
  | n+1 => step (phase n) (states n)

/-- Three rows of Table 1 and the eight exponents from Theorem 1. -/
def rowR (i : Fin 16) : Nat := [1,0,12,15,9,8,0,7,9,0,12,15,9,8,0,15].getD i.val 0
def rowH (i : Fin 16) : Nat := [0,12,3,8,12,4,3,4,8,4,3,0,4,12,11,12].getD i.val 0
def rowS (i : Fin 16) : Nat := [1,2,8,7,9,10,12,7,9,2,8,7,9,10,12,15].getD i.val 0
def delta (i : Nat) : Nat := [0,1,3,0,0,1,2,0].getD (i%8) 0

/-- The cyclic memory predicted by Table 1. Index arithmetic here is in Fin 16. -/
def column (j : Fin 16) : Memory :=
  ⟨rowR j, rowR (j+15), rowR (j+14), rowR (j+13),
   rowH (j+15), rowS (j+15), rowS (j+14), rowS (j+13)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- The finite certificate includes the transition from the last column to the first. -/
theorem table_transition : ∀ j : Fin 16, step j (column j) = column (j+1) := by
  decide

/-- After three updates every stored index is nonnegative. -/
theorem memory_agrees (n : Nat) (hn : 3 ≤ n) : states n = column (phase n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n < 3
    · have he : n = 2 := by omega
      subst n
      decide
    · rw [states, ih (by omega), table_transition, phase_succ]

/-- The entire residue table for every index, starting with zero padding. -/
theorem residues (i : Nat) :
    (states i).r = rowR (phase i) ∧
    (states (i+1)).h1 = rowH (phase i) ∧
    (states (i+1)).s1 = rowS (phase i) := by
  by_cases h : i < 3
  · have hs : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hs with h0 | h1 | h2 <;> subst i <;> decide
  · rw [memory_agrees i (by omega), memory_agrees (i+1) (by omega), phase_succ]
    have hj : phase i + 1 + 15 = phase i := by
      have t : ∀ j : Fin 16, j+1+15 = j := by decide
      exact t _
    simp only [column, hj, and_self]


/-- Exact exponent of two, expressed by an explicit odd cofactor. -/
def Exact (x d : Nat) : Prop := ∃ a, a % 2 = 1 ∧ x = 2^d * a

theorem odd_mul {a b : Nat} (ha : a%2 = 1) (hb : b%2 = 1) :
    (a*b)%2 = 1 := by rw [Nat.mul_mod, ha, hb]

/-- The next binary digit tests exact divisibility. -/
theorem exact_iff (x d : Nat) : Exact x d ↔ x % 2^(d+1) = 2^d := by
  rw [Nat.pow_succ]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have e : a = 1 + 2 * (a / 2) := by omega
    have he : 2^d * a = 2^d + 2^d*2*(a/2) := by
      conv => lhs; rw [e, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
    rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    have hp := Nat.two_pow_pos d
    omega
  · intro h
    let t := x / (2^d*2)
    refine ⟨1+2*t, by omega, ?_⟩
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
    have he := Nat.mod_add_div x (2^d*2)
    rw [h] at he
    exact he.symm

theorem exact_product {x y d e : Nat} (hx : Exact x d) (hy : Exact y e) :
    Exact (x*y) (d+e) := by
  rcases hx with ⟨a, ha, rfl⟩
  rcases hy with ⟨b, hb, rfl⟩
  refine ⟨a*b, odd_mul ha hb, ?_⟩
  rw [Nat.pow_add]
  ac_rfl

/-- Clearing an odd denominator does not change the exponent. -/
theorem cancel_odd {b : Nat} (hb : b%2 = 1) (d x : Nat) :
    Exact (x*b) d → Exact x d := by
  induction d generalizing x with
  | zero =>
    rw [exact_iff, exact_iff, Nat.mul_mod]
    change (x%2 * (b%2))%2 = 1 → x%2 = 1
    rw [hb, Nat.mul_one, Nat.mod_mod]
    exact id
  | succ d ih =>
    rintro ⟨a, ha, he⟩
    rw [Nat.pow_succ] at he
    have hx : x % 2 = 0 := by
      have h : (x*b) % 2 = 0 := by
        rw [he, Nat.mul_mod, Nat.mul_mod_left, Nat.zero_mul]
      rw [Nat.mul_mod, hb, Nat.mul_one, Nat.mod_mod] at h
      exact h
    obtain ⟨w, hw⟩ := Nat.dvd_of_mod_eq_zero hx
    rw [hw] at he ⊢
    have hw' : w*b = 2^d*a := by
      apply Nat.mul_left_cancel (n:=2) (by decide)
      rw [← Nat.mul_assoc, he]
      ac_rfl
    rcases ih w ⟨a, ha, hw'⟩ with ⟨t, ht, hwt⟩
    refine ⟨t, ht, ?_⟩
    rw [hwt, Nat.pow_succ]
    ac_rfl

/-- Congruence modulo 16 preserves any exact exponent less than four. -/
theorem transfer {x y d : Nat} (h : Exact x d) (hd : d < 4) (e : y%16 = x%16) :
    Exact y d := by
  have hc : 2^(d+1) ∣ 16 := Nat.pow_dvd_pow 2 (show d+1 ≤ 4 by omega)
  rw [exact_iff] at h ⊢
  rw [← Nat.mod_mod_of_dvd y hc, e, Nat.mod_mod_of_dvd x hc, h]

/-- The final row gives an exact exponent, for every normalized residue. -/
theorem normalized (i : Nat) : Exact (states (i+1)).s1 (delta i) ∧ delta i < 4 := by
  have h : ∀ j : Fin 16, rowS j % 2^(delta j.val + 1) = 2^(delta j.val) ∧
      delta j.val < 4 := by decide
  have hd : delta (phase i).val = delta i := by
    unfold delta phase
    congr 1
    exact Nat.mod_mod_of_dvd i (show 8 ∣ 16 by decide)
  rw [(residues i).2.2, exact_iff, ← hd]
  exact h _


/-- The factorial and the product of the first i odd positive integers. -/
def fac : Nat → Nat
  | 0 => 1
  | i+1 => (i+1)*fac i

def oddPart : Nat → Nat
  | 0 => 1
  | i+1 => (2*i+1)*oddPart i

theorem fac_positive (i : Nat) : 0 < fac i := by
  induction i with
  | zero => decide
  | succ i ih => exact Nat.mul_pos (Nat.succ_pos i) ih

theorem oddPart_odd (i : Nat) : oddPart i % 2 = 1 := by
  induction i with
  | zero => decide
  | succ i ih => exact odd_mul (by omega) ih

/-- Splitting the even and odd factors in (2i)! -/
theorem factorial_split (i : Nat) : fac (2*i) = fac i * 2^i * oddPart i := by
  induction i with
  | zero => decide
  | succ i ih =>
    have e : 2*(i+1) = 2*i+1+1 := by omega
    rw [e, fac, fac, ih, fac.eq_2 i, oddPart.eq_2 i, Nat.pow_succ, ← e]
    ac_rfl

/-- The factorial quotient in Section 5 contributes 2i powers after squaring. -/
theorem quotient_exact (i : Nat) :
    Exact ((fac (2*i+1) / fac i)^2) (2*i) := by
  have he : fac (2*i+1) = fac i * (2^i * oddPart (i+1)) := by
    rw [fac, factorial_split, oddPart.eq_2 i]
    ac_rfl
  have ho : Exact (fac (2*i+1) / fac i) i := by
    refine ⟨oddPart (i+1), oddPart_odd _, ?_⟩
    rw [he, Nat.mul_div_cancel_left _ (fac_positive _)]
  rw [Nat.pow_two]
  simpa only [← Nat.two_mul] using (exact_product ho ho)

/-- The remaining input for an even diagonal term A is the normalization
A = ((2i+1)! / i!)² (a/b), with b odd and a/b reducing to the computed s_i. -/
def EvenInput (i A : Nat) : Prop :=
  ∃ a b, b%2 = 1 ∧ a%16 = ((states (i+1)).s1*b)%16 ∧
    A*b = (fac (2*i+1) / fac i)^2 * a

/-- Theorem 1 at even indices under the indicated coefficient identification. -/
theorem even_index (i A : Nat) (h : EvenInput i A) :
    Exact A (2*i + delta i) := by
  rcases h with ⟨a, b, hb, hr, he⟩
  have ht : Exact b 0 := ⟨b, hb, by simp⟩
  have hs := normalized i
  have ha : Exact a (delta i) :=
    transfer (exact_product hs.1 ht) hs.2 hr
  apply cancel_odd hb
  rw [he]
  exact exact_product (quotient_exact i) ha

/-- Number of ones in base two, by repeated Euclidean division. -/
def ones (n : Nat) : Nat :=
  if n = 0 then 0 else n%2 + ones (n/2)
termination_by n
decreasing_by omega

theorem ones_even (n : Nat) : ones (2*n) = ones n := by
  by_cases h : n = 0
  · subst n; rfl
  · rw [ones, if_neg (by omega), Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by decide)]
    simp

theorem ones_odd (n : Nat) : ones (2*n+1) = 1 + ones n := by
  rw [ones, if_neg (by omega), show (2*n+1)%2 = 1 by omega, show (2*n+1)/2 = n by omega]

/-- Legendre's formula at the prime two, proved by induction on the binary digits. -/
theorem factorial_exact (n : Nat) : Exact (fac n) (n - ones n) ∧ ones n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0
    · subst n
      rw [ones, if_pos rfl]
      exact ⟨⟨1, rfl, rfl⟩, by decide⟩
    let m := n/2
    obtain ⟨hm, hb⟩ := ih m (by unfold m; omega)
    have h2 : Exact (fac (2*m)) (m-ones m + m) := by
      rw [factorial_split, Nat.mul_assoc]
      exact exact_product hm ⟨oddPart m, oddPart_odd m, rfl⟩
    have hc : n = 2*m ∨ n = 2*m+1 := by unfold m; omega
    rcases hc with he | he
    · rw [he, ones_even, show 2*m - ones m = m-ones m + m by omega]
      exact ⟨h2, by omega⟩
    · rw [he, ones_odd, show 2*m+1 - (1+ones m) = m-ones m + m by omega]
      constructor
      · rw [fac, Nat.mul_comm]
        have hu : Exact (2*m+1) 0 := ⟨2*m+1, by omega, by simp⟩
        exact (exact_product h2 hu : Exact _ (m-ones m + m + 0))
      · omega


/-! ## Odd indices. The secant recurrence is needed only modulo two. -/

/-- Finite sum over j = 0, ..., n−1. -/
def sum (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k+1 => sum k f + f k

/-- Binomial coefficients from Pascal's recurrence. -/
def bin : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => bin n k + bin n (k+1)

theorem bin_zero (n : Nat) : bin n 0 = 1 := by cases n <;> rfl

theorem bin_above (n k : Nat) (h : n < k) : bin n k = 0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [bin, ih k (by omega), ih (k+1) (by omega)]

theorem bin_symm (a b : Nat) : bin (a+b) a = bin (a+b) b := by
  induction a generalizing b with
  | zero =>
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [Nat.add_succ, bin_zero, bin, bin_above (0+b) (b+1) (by omega), Nat.add_zero]
      rw [bin_zero] at ih
      exact ih
  | succ a ih =>
    induction b with
    | zero =>
      rw [Nat.add_zero, bin.eq_4 a a, bin_above a (a+1) (by omega), Nat.add_zero, bin_zero]
      exact (ih 0).trans (bin_zero a)
    | succ b jh =>
      have ha : bin (a+b+1) a = bin (a+b+1) (b+1) := ih (b+1)
      have hb : bin (a+b+1) (a+1) = bin (a+b+1) b := by
        rw [show a+b+1 = a+1+b by omega]
        exact jh
      rw [show a+1+(b+1) = a+b+1+1 by omega, bin.eq_4 (a+b+1) a, bin.eq_4 (a+b+1) b, ha, hb, Nat.add_comm]

/-- For j>0, the two halves of the central binomial coefficient are equal. -/
theorem central_even (j : Nat) (h : j>0) : bin (2*j) j % 2 = 0 := by
  cases j with
  | zero => omega
  | succ j =>
    rw [show 2*(j+1) = j+(j+1)+1 by omega, bin, bin_symm j (j+1)]
    omega

theorem prefix_pascal (m n : Nat) :
    sum (n+1) (bin (m+1)) = sum (n+1) (bin m) + sum n (bin m) := by
  induction n with
  | zero => simp only [sum, bin_zero, Nat.add_zero]
  | succ n ih =>
    rw [sum, ih, bin]
    rw [sum.eq_2 (bin m) (n+1), sum.eq_2 (bin m) n]
    omega

theorem full_bin (n : Nat) : sum (n+1) (bin n) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefix_pascal, sum, bin_above n (n+1) (by omega), ih, Nat.pow_succ]
    omega

theorem split_pairs (m : Nat) (f : Nat → Nat) :
    1 + sum m (fun j => f (2*j+1) + f (2*j+2)) + f 0 =
      1 + sum (2*m+1) f := by
  induction m with
  | zero => simp [sum]
  | succ m ih =>
    rw [show 2*(m+1)+1 = 2*m+1+1+1 by omega]
    rw [sum, sum.eq_2 f (2*m+1+1), sum.eq_2 f (2*m+1), show 2*m+1+1=2*m+2 by omega]
    omega

/-- The positive even entries in row 2(m+1) of Pascal's triangle sum to an odd number. -/
theorem positive_even_sum (m : Nat) :
    sum (m+1) (fun j => bin (2*(m+1)) (2*j+2)) % 2 = 1 := by
  have h := split_pairs (m+1) (bin (2*m+1))
  have e : 2*(m+1) = 2*m+1+1 := by omega
  rw [e, sum.eq_2 _ (2*m+1+1), bin_above (2*m+1) (2*m+1+1) (by omega), full_bin, bin_zero,
      Nat.pow_succ] at h
  have f : (fun j => bin (2*(m+1)) (2*j+2)) =
      (fun j => bin (2*m+1) (2*j+1) + bin (2*m+1) (2*j+2)) := by
    funext j
    rw [e, bin]
  rw [f]
  omega

theorem sum_mod {f g : Nat → Nat} (n : Nat) (h : ∀ j, j < n → f j % 2 = g j % 2) :
    sum n f % 2 = sum n g % 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum, sum.eq_2 g n, Nat.add_mod, Nat.add_mod (sum n g), h n (by omega),
        ih (by intro j hj; exact h j (by omega))]

/-- The coefficient relation for cos(x) sec(x) = 1, reduced modulo 2.
E j represents the even secant number E_(2j). -/
def SecantInput (E : Nat → Nat) : Prop :=
  E 0 = 1 ∧ ∀ m, E (m+1) % 2 =
    sum (m+1) (fun j => bin (2*(m+1)) (2*j+2) * E (m-j)) % 2

theorem secant_odd {E : Nat → Nat} (he : SecantInput E) (n : Nat) : E n % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [he.1]
    | succ n =>
      rw [he.2 n]
      apply Eq.trans _ (positive_even_sum n)
      apply sum_mod
      intro j hj
      rw [Nat.mul_mod, ih (n-j) (by omega), Nat.mul_one, Nat.mod_mod]


/-- The integer sum of residue representatives for the odd-index formula
in Section 5. Only its parity matters. -/
def convolution (E : Nat → Nat) (i : Nat) :=
  sum (i+1) (fun j =>
    bin (2*i) (2*j) * bin (2*j) j * E (i-j) * (states j).r)

theorem convolution_odd {E : Nat → Nat} (h : SecantInput E) (i : Nat) :
    convolution E i % 2 = 1 := by
  let f := fun j => bin (2*i) (2*j) * bin (2*j) j * E (i-j) * (states j).r
  have first : f 0 = E i := by
    change bin (2*i) 0 * 1 * E i * 1 = E i
    rw [bin_zero, Nat.one_mul, Nat.mul_one]
  have more (j : Nat) (hj : j > 0) : f j % 2 = 0 := by
    unfold f
    rw [Nat.mul_mod, Nat.mul_mod (_*_), Nat.mul_mod (bin _ _) (bin _ _),
        central_even j hj, Nat.mul_zero, Nat.zero_mod, Nat.zero_mul, Nat.zero_mod,
        Nat.zero_mul, Nat.zero_mod]
  have partial_sum (n : Nat) : sum (n+1) f % 2 = 1 := by
    induction n with
    | zero =>
      rw [sum, sum, Nat.zero_add, first, secant_odd h]
    | succ n ih =>
      rw [sum, Nat.add_mod, ih, more (n+1) (by omega)]
  exact partial_sum i

/-- The remaining input for an odd diagonal term A. After clearing an odd
denominator b, A/(2i)! = m/b, with m congruent to b times the normalized
convolution modulo two. Signs of rational terms disappear in this reduction. -/
def OddInput (E : Nat → Nat) (i A : Nat) : Prop :=
  ∃ m b, b%2 = 1 ∧ A*b = fac (2*i)*m ∧ m%2 = (convolution E i * b)%2

/-- Theorem 1 at odd indices from the secant and convolution identities. -/
theorem odd_index {E : Nat → Nat} (he : SecantInput E) (i A : Nat)
    (h : OddInput E i A) : Exact A (2*i - ones i) := by
  rcases h with ⟨m, b, hb, ha, hm⟩
  have hm' : Exact m 0 := ⟨m, hm.trans (odd_mul (convolution_odd he i) hb), by simp⟩
  have hf := (factorial_exact (2*i)).1
  rw [ones_even] at hf
  apply cancel_odd hb
  rw [ha]
  exact (exact_product hf hm' : Exact _ ((2*i - ones i) + 0))


/-! ## The factorial divisibility and the exceptional odd quotients. -/

theorem ones_positive (n : Nat) (hn : n > 0) : 1 ≤ ones n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [ones, if_neg (by omega)]
    by_cases h : n/2 = 0
    · omega
    · have := ih (n/2) (by omega) (by omega)
      omega

theorem single_bit (n : Nat) : ones n = 1 ↔ ∃ e : Nat, n = 2^e := by
  constructor
  · induction n using Nat.strongRecOn with
    | ind n ih =>
      intro h
      by_cases hz : n = 0
      · rw [hz, ones, if_pos rfl] at h
        contradiction
      by_cases hy : n = 1
      · exact ⟨0, hy⟩
      have hn := ones_positive (n/2) (by omega)
      rw [ones, if_neg hz] at h
      obtain ⟨e, he⟩ := ih (n/2) (by omega) (by omega)
      exact ⟨e+1, by rw [Nat.pow_succ, ← he]; omega⟩
  · rintro ⟨e, rfl⟩
    induction e with
    | zero =>
      change ones (2*0+1) = 1
      rw [ones_odd, ones, if_pos rfl]
    | succ e ih => rw [Nat.pow_succ, Nat.mul_comm, ones_even, ih]

/-- Stripping off a known power of two yields an odd number exactly when
the power stripped off was the full two-part. -/
theorem strip {y d e : Nat} (hy : Exact y d) (he : e ≤ d) :
    2^e ∣ y ∧ ((y / 2^e) % 2 = 1 ↔ d = e) := by
  rcases hy with ⟨t, ht, rfl⟩
  have e' : 2^d*t = 2^e * (2^(d-e)*t) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le he]
  rw [e', Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  refine ⟨⟨_, rfl⟩, ?_⟩
  by_cases hd : d = e
  · rw [hd, Nat.sub_self, Nat.pow_zero, Nat.one_mul, ht]
    simp
  · have hp : d-e = (d-e-1)+1 := by omega
    rw [hp, Nat.pow_succ, Nat.mul_mod, Nat.mul_mod_left, Nat.zero_mul, Nat.zero_mod]
    omega

/-- The table singles out the only excluded power of two, i+1=2. -/
theorem exceptional (i : Nat) :
    ones (i+1) + delta i = 1 ↔
      2*i+2 = 2 ∨ (8 ≤ 2*i+2 ∧ ∃ e : Nat, 2*i+2 = 2^e) := by
  have hpos := ones_positive (i+1) (by omega)
  have hpow : ones (i+1) = 1 ↔ ∃ e : Nat, 2*i+2 = 2^e := by
    rw [show 2*i+2 = 2*(i+1) by omega]
    exact (ones_even (i+1) ▸ single_bit (2*(i+1)))
  constructor
  · intro h
    by_cases hx : i ≤ 2
    · have hx' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hx' with h0 | h1 | h2
      · left; omega
      · rw [h1, show delta 1 = 1 by decide] at h
        rw [h1] at hpos
        omega
      · rw [h2, show delta 2 = 3 by decide] at h
        omega
    · exact Or.inr ⟨by omega, hpow.mp (by omega)⟩
  · rintro (h | ⟨hl, hp⟩)
    · have hi : i = 0 := by omega
      rw [hi, show delta 0 = 0 by decide, Nat.add_zero]
      exact (single_bit 1).mpr ⟨0, rfl⟩
    · have hw := hpow.mpr hp
      obtain ⟨e, he⟩ := (single_bit _).mp hw
      have hd : 4 ∣ i+1 := by
        rw [he]
        cases e with
        | zero => simp at he; omega
        | succ e =>
          cases e with
          | zero => simp at he; omega
          | succ e => exact Nat.pow_dvd_pow 2 (show 2 ≤ e+1+1 by omega)
      have hc : i%8 = 3 ∨ i%8 = 7 := by omega
      rw [hw]
      unfold delta
      rcases hc with h3 | h7
      · rw [h3]; decide
      · rw [h7]; decide


/-- The three coefficient identifications from the paper plus A₀=1.
The inputs are explicit hypotheses, with no underlying sequence assumed to exist. -/
structure CoefficientData (A E : Nat → Nat) : Prop where
  initial : A 0 = 1
  secant : SecantInput E
  odd : ∀ i, OddInput E i (A (2*i+1))
  even : ∀ i, EvenInput i (A (2*i+2))

/-- Theorem 1 for every sequence with the stated coefficient data. -/
theorem diagonal {A E : Nat → Nat} (h : CoefficientData A E) (i : Nat) :
    Exact (A (2*i+1)) (2*i - ones i) ∧ Exact (A (2*i+2)) (2*i + delta i) :=
  ⟨odd_index h.secant i _ (h.odd i), even_index i _ (h.even i)⟩

/-- Corollary 2 at all indices, under the same coefficient assumptions.
The factorial exponent is supplied by factorial_exact. -/
theorem divisibility {A E : Nat → Nat} (h : CoefficientData A E) (n : Nat) :
    2^(n-ones n) ∣ 2*A n ∧
      ((2*A n / 2^(n-ones n))%2 = 1 ↔ n = 2 ∨ (8 ≤ n ∧ ∃ e : Nat, n = 2^e)) := by
  have two : Exact 2 1 := ⟨1, rfl, rfl⟩
  by_cases hz : n = 0
  · rw [hz, h.initial, Nat.zero_sub]
    simp
  have hn : (∃ i, n = 2*i+1) ∨ (∃ i, n = 2*i+2) := by
    by_cases ho : n%2 = 1
    · exact Or.inl ⟨n/2, by omega⟩
    · exact Or.inr ⟨n/2-1, by omega⟩
  rcases hn with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have hy := exact_product two (diagonal h i).1
    have hw := (factorial_exact i).2
    have hs := strip (e:=2*i+1-ones (2*i+1)) hy (by rw [ones_odd]; omega)
    refine ⟨hs.1, hs.2.trans ?_⟩
    rw [ones_odd]
    constructor
    · intro; omega
    · rintro (h2 | ⟨h8,e,he⟩)
      · omega
      · cases e with
        | zero => simp at he; omega
        | succ e => rw [Nat.pow_succ] at he; omega
  · have hy := exact_product two (diagonal h i).2
    have hw := (factorial_exact (i+1)).2
    have hp := ones_positive (i+1) (by omega)
    have hc : ones (2*i+2) = ones (i+1) := by
      rw [show 2*i+2=2*(i+1) by omega, ones_even]
    have hs := strip (e:=2*i+2-ones (2*i+2)) hy (by rw [hc]; omega)
    refine ⟨hs.1, hs.2.trans ?_⟩
    rw [hc, ← exceptional i]
    omega


/-! ## Coefficient reduction, including arbitrary tails. -/

/-- Falling product. A zero factor makes it zero for k>i. -/
def falling (i : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => falling i k * (i-k)

/-- C(i,k) of Section 3, used only when k≥2. -/
def coeff (i k : Nat) := (falling i k)^2 / 4

theorem even_pair (i : Nat) : 2 ∣ i * (i-1) := by
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.mul_mod]
  by_cases h : i%2 = 0
  · rw [h, Nat.zero_mul]
  · rw [show (i-1)%2 = 0 by omega, Nat.mul_zero]

theorem first_coefficients (i : Nat) :
    coeff i 2 = c2 i ∧ coeff i 3 = c3 i := by
  unfold coeff c3 c2
  have f : falling i 2 = i*(i-1) := by simp [falling]
  obtain ⟨a, ha⟩ := even_pair i
  rw [falling.eq_2 _ 2, f, ha, Nat.mul_div_cancel_left _ (show 0<2 by decide)]
  rw [show 2*a*(i-2) = 2*(a*(i-2)) by ac_rfl]
  rw [Nat.mul_pow, Nat.mul_pow 2 (a*(i-2)), show 2^2 = 4 by decide]
  rw [Nat.mul_div_cancel_left _ (show 0<4 by decide),
      Nat.mul_div_cancel_left _ (show 0<4 by decide), Nat.mul_pow]
  exact ⟨rfl,rfl⟩

/-- Four consecutive integers give at least three factors of two. -/
theorem four_factors (i : Nat) : 8 ∣ falling i 4 := by
  by_cases h : i < 3
  · rw [falling.eq_2 _ 3, show i-3 = 0 by omega, Nat.mul_zero]
    exact Nat.dvd_zero _
  let j : Fin 8 := ⟨i%8, by omega⟩
  have check : ∀ t : Fin 8,
      (((t.val * ((t.val+7)%8))%8 * ((t.val+6)%8))%8 * ((t.val+5)%8))%8 = 0 := by decide
  apply Nat.dvd_of_mod_eq_zero
  have hx : falling i 4 = i*(i-1)*(i-2)*(i-3) := by simp [falling]
  rw [hx, Nat.mul_mod, Nat.mul_mod (i*(i-1)), Nat.mul_mod i (i-1)]
  rw [show (i-1)%8 = (j.val+7)%8 by unfold j; simp; omega,
      show (i-2)%8 = (j.val+6)%8 by unfold j; simp; omega,
      show (i-3)%8 = (j.val+5)%8 by unfold j; simp; omega]
  exact check j

theorem long_factors (i k : Nat) (hk : 4 ≤ k) : 8 ∣ falling i k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k < 4
    · rw [show k+1 = 4 by omega]
      exact four_factors i
    · rw [falling]
      exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right _ _)

/-- Every term with k≥4 disappears after reduction modulo sixteen. -/
theorem tail_vanishes (i k : Nat) (hk : 4 ≤ k) : 16 ∣ coeff i k := by
  obtain ⟨a, ha⟩ := long_factors i k hk
  unfold coeff
  rw [ha, Nat.mul_pow, show 8^2 = 4*16 by decide, Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (show 0<4 by decide)]
  exact Nat.dvd_mul_right _ _

theorem square_mod (a : Nat) : a^2 % 16 = (a%8)^2 % 16 := by
  have eq : ∀ j : Fin 16, j.val^2 % 16 = (j.val%8)^2 % 16 := by decide
  calc
    a^2 % 16 = (a%16)^2 % 16 := by rw [Nat.pow_two, Nat.mul_mod, Nat.pow_two]
    _ = (a%16%8)^2 % 16 := eq (phase a)
    _ = (a%8)^2 % 16 := by rw [Nat.mod_mod_of_dvd a (show 8 ∣ 16 by decide)]

/-- The two active coefficients depend only on i modulo 16 despite division by four. -/
theorem coeff_period (i : Nat) :
    coeff i 2 % 16 = c2 (phase i).val % 16 ∧
    coeff i 3 % 16 = c3 (phase i).val % 16 := by
  let j := i%16
  have hp : i*(i-1)%16 = j*(j-1)%16 := by
    by_cases h : j = 0
    · rw [Nat.mul_mod, show i%16=0 from h, h, Nat.zero_mul, Nat.zero_mul]
    · rw [Nat.mul_mod, show (i-1)%16 = j-1 by unfold j at *; omega]
  have h2 : c2 i % 16 = c2 j % 16 := by
    unfold c2
    rw [square_mod, square_mod (j*(j-1)/2)]
    rw [show (i*(i-1)/2)%8 = (j*(j-1)/2)%8 by omega]
  rw [(first_coefficients i).1, (first_coefficients i).2]
  refine ⟨h2, ?_⟩
  change c3 i % 16 = c3 j % 16
  unfold c3
  rw [Nat.mul_mod, Nat.mul_mod (c2 j), h2]
  by_cases h : j < 2
  · have hz : c2 j = 0 := by
      have hj : j = 0 ∨ j = 1 := by omega
      rcases hj with hj | hj <;> rw [hj] <;> decide
    rw [hz, Nat.zero_mod, Nat.zero_mul, Nat.zero_mul]
  · rw [square_mod, square_mod (j-2)]
    rw [show (i-2)%8 = (j-2)%8 by unfold j at *; omega]


/-- A complete sum over k=2,...,i, with arbitrary integral residue data f(k). -/
def weighted (i : Nat) (f : Nat → Nat) :=
  sum (i-1) (fun j => coeff i (j+2) * f (j+2))

/-- The finite two-term reduction also covers i=0,1,2, when terms are absent. -/
theorem weighted_mod (i : Nat) (f : Nat → Nat) :
    weighted i f % 16 =
      (c2 (phase i).val * f 2 + c3 (phase i).val * f 3) % 16 := by
  let g := fun j => coeff i (j+2) * f (j+2)
  have long (m : Nat) : sum (m+2) g % 16 = (g 0 + g 1) % 16 := by
    induction m with
    | zero => simp [sum]
    | succ m ih =>
      rw [sum, Nat.add_mod]
      have hz : (g (m+2))%16 = 0 := by
        unfold g
        rw [Nat.mul_mod, Nat.mod_eq_zero_of_dvd (tail_vanishes i _ (by omega)),
            Nat.zero_mul, Nat.zero_mod]
      rw [hz, Nat.add_zero, Nat.mod_mod, ih]
  have tt : weighted i f % 16 = (g 0 + g 1) % 16 := by
    by_cases h : i < 3
    · have hc : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hc with h0 | h1 | h2 <;> subst i <;>
        simp [weighted, g, sum, coeff, falling]
    · unfold weighted
      rw [show i-1 = i-3+2 by omega]
      exact long (i-3)
  rw [tt]
  change (coeff i 2 * f 2 + coeff i 3 * f 3)%16 = _
  rw [Nat.add_mod, Nat.mul_mod (coeff i 2), Nat.mul_mod (coeff i 3),
      (coeff_period i).1, (coeff_period i).2,
      ← Nat.mul_mod, ← Nat.mul_mod, ← Nat.add_mod]

/-- A modular update before truncating the two sums. The functions passed
as tailH and tailR provide arbitrary remaining factors for k≥4. They may
depend on the preceding history. The terms of degrees 2 and 3 are fixed
by the residue data of the tangent series. -/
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

/-- The two sums of the modular recurrence are exactly represented by the
three-column memory, regardless of how the inactive terms were obtained. -/
theorem fullStep_eq (i : Nat) (x : Memory) (a b : Nat → Nat) :
    fullStep i x a b = step (phase i) x := by
  simp only [fullStep, step, weighted_mod, (coeff_period i).1, if_true,
    show ¬ (3:Nat) = 2 by decide, if_false]

/-- Any zero-padded trajectory satisfying the modular equations, even with
arbitrary higher summands, must be the trajectory used in the valuation proof. -/
theorem unique_states (X : Nat → Memory) (init : X 0 = start)
    (recurrence : ∀ i, ∃ a b, X (i+1) = fullStep i (X i) a b) (i : Nat) :
    X i = states i := by
  induction i with
  | zero => exact init
  | succ i ih =>
    obtain ⟨a, b, e⟩ := recurrence i
    rw [e, fullStep_eq, ih, states]


/-! ## The triangle and the boundary identities of Section 2. -/

/-- Given row n, build row n+1. We only use entries through n+1. -/
def nextRow (n : Nat) (previous : Nat → Nat) : Nat → Nat
  | 0 => 0
  | 1 => previous n
  | k+2 => nextRow n previous (k+1) + (n-1) * previous (n+1-(k+2))

/-- The original modified Entringer triangle in equation (1). -/
def triangle : Nat → Nat → Nat
  | 0 => fun k => if k = 0 then 1 else 0
  | n+1 => nextRow n (triangle n)

/-- Kurkov's diagonal A. -/
def kurkov (n : Nat) : Nat := triangle n n

theorem first_entries :
    [kurkov 0, kurkov 1, kurkov 2, kurkov 3, kurkov 4, kurkov 5,
     kurkov 6, kurkov 7, kurkov 8, kurkov 9] =
    [1, 1, 1, 2, 8, 56, 640, 10960, 264640, 8581760] := by decide

/-- The left and right boundary entries used to identify the two series in Lemma 3. -/
theorem boundaries (i : Nat) :
    triangle (i+2) 1 = kurkov (i+1) ∧ triangle (i+2) (i+1) = kurkov (i+2) := by
  constructor
  · rfl
  · unfold kurkov
    rw [triangle.eq_2 (i+1), nextRow.eq_3, Nat.sub_self]
    have hz : triangle (i+1) 0 = 0 := rfl
    simp only [hz, Nat.mul_zero, Nat.add_zero]

/-- Numerator of B(i,j) = T(i+j+2,i+1)/(i+j)!. -/
def numerator (i j : Nat) : Nat := triangle (i+j+2) (i+1)

/-- The coefficient relation B(i+1,j) = B(i,j+1) + B(j,i), with
factorial denominators cleared. This is the discrete input of the ODE. -/
theorem folded_rows (i j : Nat) :
    numerator (i+1) j * fac (i+j) =
      numerator i (j+1) * fac (i+j) + numerator j i * fac (i+j+1) := by
  unfold numerator
  rw [show i+1+j = i+j+1 by omega, show i+(j+1) = i+j+1 by omega,
      show j+i = i+j by omega, triangle.eq_2 (i+j+2), nextRow.eq_3,
      show i+j+2+1-(i+2) = j+1 by omega, show i+j+2-1 = i+j+1 by omega,
      Nat.add_mul, fac.eq_2 (i+j)]
  ac_rfl


/-- Interface to the remaining power-series argument. X records consecutive
columns of normalized coefficients modulo 16. The two rational coefficient
identities are stated with odd denominators cleared, at precisely the
precision needed. They do not mention any entries of the claimed table. -/
structure Identifications (E : Nat → Nat) (X : Nat → Memory) : Prop where
  init : X 0 = start
  rec_step : ∀ i, ∃ a b, X (i+1) = fullStep i (X i) a b
  secant : SecantInput E
  even_coeff : ∀ i, ∃ a b, b%2 = 1 ∧ a%16 = ((X (i+1)).s1*b)%16 ∧
    kurkov (2*i+2)*b = (fac (2*i+1) / fac i)^2 * a
  odd_coeff : ∀ i, ∃ m b, b%2 = 1 ∧ kurkov (2*i+1)*b = fac (2*i)*m ∧
    m%2 = (sum (i+1) (fun j =>
      bin (2*i) (2*j) * bin (2*j) j * E (i-j) * (X j).r) * b)%2

/-- The untruncated modular recurrence suffices for the two reduced coefficient inputs. -/
theorem coefficient_bridge {E : Nat → Nat} {X : Nat → Memory} (h : Identifications E X) :
    CoefficientData kurkov E := by
  have he : X = states := funext (unique_states X h.init h.rec_step)
  subst X
  exact ⟨rfl, h.secant, h.odd_coeff, h.even_coeff⟩

/-- Conditional version of Theorem 1 and Corollary 2 for the actual diagonal.
The hypothesis is the precise part of the paper still needed from the
power-series argument. No proof of that hypothesis is asserted here. -/
theorem kurkov_conditional {E : Nat → Nat} {X : Nat → Memory} (h : Identifications E X) :
    (∀ i, Exact (kurkov (2*i+1)) (2*i - ones i) ∧
      Exact (kurkov (2*i+2)) (2*i + delta i)) ∧
    (∀ n, 2^(n-ones n) ∣ 2*kurkov n ∧
      ((2*kurkov n / 2^(n-ones n))%2 = 1 ↔
        n = 2 ∨ (8 ≤ n ∧ ∃ e : Nat, n = 2^e))) :=
  ⟨diagonal (coefficient_bridge h), divisibility (coefficient_bridge h)⟩

end SolvedMath.Valuation
