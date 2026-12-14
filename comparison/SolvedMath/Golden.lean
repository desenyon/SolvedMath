import Std

/-!
# Shifted complementary sequences, Section 4

This file proves the transfer lemma and the mean and oscillation identities
of Section 4.1. It constructs the profile inverse by bounded search and
checks preservation of the period and the step bounds. The comparison
lemma assumes the input sequence's counting identity, nonnegativity of the
counts and the lower bound on its steps.

The initial estimates, finite certificates, application of these lemmas to
the sequence and automaticity are not proved in this file.
-/

namespace SolvedMath.Golden

abbrev Profile := Int → Int

/-- The inverse I(t) is the least index i with 2i + X(i) ≥ t. -/
def Inverse (X I : Profile) : Prop :=
  ∀ t i, I t ≤ i ↔ t ≤ 2 * i + X i

/-- For the actual counting function N only indices i ≥ 0 are relevant. -/
def Counts (Y N : Profile) : Prop :=
  ∀ t i, 0 ≤ t → 0 ≤ i → (N t ≤ i ↔ t ≤ 2 * i + Y i)

/-- This half of the step bound makes the peak positions strictly increasing. -/
def Down (X : Profile) : Prop := ∀ i, X i - 1 ≤ X (i+1)

def F (I : Profile) (t : Int) := t - 2 * I t

/-- The expression for Q without denominators. -/
def Q (k : Int) (I : Profile) (t : Int) := k - t + I t + I (t + k)

theorem twiceQ (k : Int) (I : Profile) (t : Int) :
    2 * Q k I t = 3*k - F I t - F I (t+k) := by
  unfold Q F
  omega

/-- If a proposed upper profile dominates the true one on [a,b], the
inverse inequality holds on [2a+k,2b]. The lower bound is simultaneous. -/
theorem sandwich {Y N L H A B : Profile} {a b k t : Int}
    (hy : Counts Y N) (ha : Inverse L A) (hb : Inverse H B)
    (hN : ∀ i, 0 ≤ i → 0 ≤ N i) (dY : Down Y) (dL : Down L)
    (hk : 0 ≤ k) (ha0 : 0 ≤ a) (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i ≤ b → 0 ≤ L i ∧ L i ≤ Y i ∧ Y i ≤ H i ∧ H i ≤ k)
    (ht₀ : 2*a+k ≤ t) (ht₁ : t ≤ 2*b) :
    B t ≤ N t ∧ N t ≤ A t := by
  have t0 : 0 ≤ t := by omega
  have s := h a (by omega) hab
  have e := h b hab (by omega)
  have highA : A t ≤ b := (ha t b).mpr (by omega)
  have lowN : a ≤ N t := by
    by_cases hzero : a = 0
    · exact hzero.symm ▸ hN t t0
    · have h1 := hy t (a-1) t0 (by omega)
      have h2 := dY (a-1)
      rw [show a-1+1 = a by omega] at h2
      omega
  have lowA : a ≤ A t := by
    have := ha t (a-1)
    have h2 := dL (a-1)
    rw [show a-1+1 = a by omega] at h2
    omega
  have highN : N t ≤ b := (hy t b t0 (by omega)).mpr (by omega)
  have hn := h (N t) lowN highN
  have hl := h (A t) lowA highA
  have tn := (hy t (N t) t0 (by omega)).mp (by omega)
  have ta := (ha t (A t)).mp (by omega)
  exact ⟨(hb t (N t)).mpr (by omega), (hy t (A t) t0 (by omega)).mpr (by omega)⟩

/-- Section 4, transfer lemma. As in the paper the formula for Y is assumed.
No periodicity hypothesis is needed for this part. -/
theorem transfer {Y N L H A B : Profile} {a b k n : Int}
    (hy : Counts Y N) (ha : Inverse L A) (hb : Inverse H B)
    (hN : ∀ i, 0 ≤ i → 0 ≤ N i) (dY : Down Y) (dL : Down L)
    (hk : 0 ≤ k) (ha0 : 0 ≤ a)
    (h : ∀ i, a ≤ i → i ≤ b → 0 ≤ L i ∧ L i ≤ Y i ∧ Y i ≤ H i ∧ H i ≤ k)
    (eq : Y n = Q k N n) (h₀ : 2*a+k ≤ n) (h₁ : n ≤ 2*b-k) :
    Q k B n ≤ Y n ∧ Y n ≤ Q k A n := by
  have h0 := sandwich (t := n) hy ha hb hN dY dL hk ha0 (by omega) h h₀ (by omega)
  have h1 := sandwich (t := n+k) hy ha hb hN dY dL hk ha0 (by omega) h
              (by omega) (by omega)
  unfold Q at *
  omega

/-- Endpoints of the next interval in the comparison. -/
theorem overlapping (k p : Int) (hk : 0 ≤ k) :
    2 * ((3*p-1)*k) + k = (3*(2*p)-1)*k ∧
    2 * ((6*p+1)*k) - k = (6*(2*p)+1)*k ∧
    (3*(2*p)-1)*k ≤ (6*p+1)*k := by
  simp only [Int.add_mul, Int.sub_mul, Int.one_mul, Int.mul_assoc]
  omega

def Periodic (X : Profile) (d : Int) := ∀ i, X (i+d) = X i

theorem fPeriod {X I : Profile} {d : Int} (inv : Inverse X I)
    (per : Periodic X d) : Periodic (F I) (2*d) := by
  intro t
  have eq : ∀ i, I (t+2*d) ≤ i+d ↔ I t ≤ i := by
    intro i
    rw [inv, inv, per]
    omega
  have h1 := (eq (I t)).mpr (by omega)
  have h2 := (eq (I (t+2*d)-d)).mp (by omega)
  unfold F
  omega

theorem periodMultiple {X : Profile} {d : Int} (per : Periodic X d)
    (m : Nat) (t : Int) : X (t + (m : Int)*d) = X t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul, ← Int.add_assoc, per, ih]

/-- Section 4, Q preserves a period d when k is an odd positive multiple. -/
theorem qPeriod {X I : Profile} {d k : Int} (inv : Inverse X I)
    (per : Periodic X d) (m : Nat) (hk : k = d + (m : Int)*(2*d)) :
    Periodic (Q k I) d := by
  have fp := fPeriod inv per
  intro t
  have h1 := periodMultiple fp m (t+d)
  have h2 := periodMultiple fp m (t+2*d)
  have a := twiceQ k I (t+d)
  have b := twiceQ k I t
  rw [show t+d+k = t+2*d+(m : Int)*(2*d) by omega, h2, fp] at a
  rw [show t+k = t+d+(m : Int)*(2*d) by omega, h1] at b
  omega


/-- The inverse is nondecreasing. -/
theorem invMono {X I : Profile} (inv : Inverse X I) {t t' : Int}
    (h : t ≤ t') : I t ≤ I t' := by
  have := (inv t' (I t')).mp (by omega)
  exact (inv t (I t')).mpr (by omega)

/-- Each step of the inverse has size at most one. -/
theorem invStep {X I : Profile} (inv : Inverse X I) (dx : Down X)
    (t : Int) : I (t+1) ≤ I t + 1 := by
  have h₀ := (inv t (I t)).mp (by omega)
  have h₁ := dx (I t)
  exact (inv (t+1) (I t+1)).mpr (by omega)

theorem invDist {X I : Profile} (inv : Inverse X I) (dx : Down X)
    {t t' : Int} (h : t ≤ t') : I t' - I t ≤ t' - t := by
  have aux : ∀ n : Nat, I (t+(n : Int)) - I t ≤ (n : Int) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Int.natCast_succ, ← Int.add_assoc]
      have := invStep inv dx (t+n)
      omega
  have a := aux (t'-t).toNat
  rw [Int.toNat_of_nonneg (by omega), show t+(t'-t) = t' by omega] at a
  exact a

theorem fBounds {X I : Profile} (inv : Inverse X I) (t : Int) :
    X (I t-1)-1 ≤ F I t ∧ F I t ≤ X (I t) := by
  have h₀ := (inv t (I t)).mp (by omega)
  have h₁ := inv t (I t-1)
  unfold F
  omega

theorem qDown {X I : Profile} (inv : Inverse X I) (k : Int) :
    Down (Q k I) := by
  intro i
  have h₀ := invMono inv (t := i) (t' := i+1) (by omega)
  have h₁ := invMono inv (t := i+k) (t' := i+1+k) (by omega)
  unfold Q
  omega

/-- Equivalent to V₊(X,d) ≤ c, expressed pointwise to avoid maxima. -/
def Rise (X : Profile) (d c : Int) : Prop :=
  ∀ i j, i ≤ j → j-i ≤ d → X j - X i ≤ c

/-- Equivalent to V₋(X,d) ≤ c. -/
def Fall (X : Profile) (d c : Int) : Prop :=
  ∀ i j, i ≤ j → j-i ≤ d → X i - X j ≤ c

theorem fRise {X I : Profile} {d c : Int} (inv : Inverse X I)
    (hc : 0 ≤ c) (r : Rise X (d/2) c) : Rise (F I) d (1+c) := by
  intro t t' htt hj
  by_cases hw : F I t' - F I t ≥ 2
  · have h₀ := fBounds inv t
    have h₁ := fBounds inv t'
    have h₂ := invMono inv htt
    unfold F at hw
    have := r (I t-1) (I t') (by omega) (by omega)
    omega
  · omega

theorem fFall {X I : Profile} {d c : Int} (inv : Inverse X I)
    (dx : Down X) (hc : 0 ≤ c) (r : Fall X (d-1) c) :
    Fall (F I) d (1+c) := by
  intro t t' htt hj
  by_cases hw : F I t' < F I t
  · have h₀ := fBounds inv t
    have h₁ := fBounds inv t'
    have h₂ := invDist inv dx htt
    unfold F at hw
    have := r (I t) (I t'-1) (by omega) (by omega)
    omega
  · omega

/-- A fall of Q is controlled by rises over half the distance. -/
theorem qFall {X I : Profile} {d c : Int} (inv : Inverse X I)
    (k : Int) (hc : 0 ≤ c) (r : Rise X (d/2) c) :
    Fall (Q k I) d (1+c) := by
  intro i j hi hj
  have h₀ := fRise (d := d) inv hc r i j hi hj
  have h₁ := fRise (d := d) inv hc r (i+k) (j+k) (by omega) (by omega)
  have h₂ := twiceQ k I i
  have h₃ := twiceQ k I j
  omega

/-- A rise of Q is controlled by falls over at most d-1 steps. -/
theorem qRise {X I : Profile} {d c : Int} (inv : Inverse X I) (dx : Down X)
    (k : Int) (hc : 0 ≤ c) (r : Fall X (d-1) c) :
    Rise (Q k I) d (1+c) := by
  intro i j hi hj
  have h₀ := fFall (d := d) inv dx hc r i j hi hj
  have h₁ := fFall (d := d) inv dx hc r (i+k) (j+k) (by omega) (by omega)
  have h₂ := twiceQ k I i
  have h₃ := twiceQ k I j
  omega

/-- A trajectory of Q starting from a constant integer profile.
A trajectory carries the inverse functions used at each step. -/
structure Trajectory (k : Int) (X I : Nat → Profile) : Prop where
  flat : ∀ i j, X 0 i = X 0 j
  inverse : ∀ h, Inverse (X h) (I h)
  update : ∀ h, X (h+1) = Q k (I h)

/-- Two-step bound by induction on the binary scale, simultaneously for
arbitrarily many applications of Q. -/
theorem riseScale {k : Int} {X I : Nat → Profile} (tr : Trajectory k X I)
    (s h : Nat) : Rise (X h) ((2 : Int)^s-1) (2*(s : Int)) := by
  induction s generalizing h with
  | zero =>
    intro i j hi hj
    simp at hj
    rw [show j = i by omega]
    omega
  | succ s ih =>
    let d : Int := 2^(s+1)-1
    have hscale : (d-1)/2 ≤ (2:Int)^s-1 := by
      dsimp [d]
      rw [Int.pow_succ]
      omega
    cases h with
    | zero =>
      intro i j _ _
      rw [tr.flat j i]
      omega
    | succ h =>
      rw [tr.update h]
      cases h with
      | zero =>
        have down : Down (X 0) := by
          intro i
          rw [tr.flat i (i+1)]
          omega
        have fall0 : Fall (X 0) (d-1) 0 := by
          intro i j _ _
          rw [tr.flat i j]
          omega
        intro i j hi hj
        have := qRise (d := d) (tr.inverse 0) down k (by omega) fall0 i j hi hj
        omega
      | succ h =>
        have down : Down (X (h+1)) := by
          rw [tr.update]
          exact qDown (tr.inverse h) k
        have small : Rise (X h) ((d-1)/2) (2*(s : Int)) := by
          intro i j hi hj
          exact ih h i j hi (by omega)
        have fall : Fall (X (h+1)) (d-1) (1+2*(s : Int)) := by
          rw [tr.update]
          exact qFall (d := d-1) (tr.inverse h) k (by omega) small
        intro i j hi hj
        have := qRise (d := d) (tr.inverse (h+1)) down k (by omega) fall i j hi hj
        omega

/-- Translation by an arbitrary integral number of periods. -/
theorem periodInt {X : Profile} {d : Int} (per : Periodic X d) (m t : Int) :
    X (t+m*d) = X t := by
  cases m with
  | ofNat m => exact periodMultiple per m t
  | negSucc n =>
    rw [Int.negSucc_eq, ← Int.natCast_succ, Int.neg_mul]
    have h := periodMultiple per (n+1) (t + -((↑(n+1) : Int)*d))
    rw [show t + -((↑(n+1) : Int)*d) + (↑(n+1) : Int)*d = t by omega] at h
    exact h.symm

/-- Section 4.1, oscillation bound in the mean-and-range lemma.
For k an odd multiple of 2^v, the value at j cannot exceed that at i by
more than 2v, for any pair of integer indices and any iterate h. -/
theorem oscillation {k : Int} {X I : Nat → Profile} (tr : Trajectory k X I)
    (v m : Nat) (hk : k = (2:Int)^v + (m : Int)*(2*2^v))
    (h : Nat) (i j : Int) : X h j - X h i ≤ 2*(v : Int) := by
  let d : Int := 2^v
  have hd : 0 < d := Int.pow_pos (by decide)
  have per : Periodic (X h) d := by
    induction h with
    | zero => exact fun t => tr.flat (t+d) t
    | succ h ih =>
      rw [tr.update]
      exact qPeriod (tr.inverse h) ih m hk
  have r₀ := Int.emod_nonneg (j-i) (show d ≠ 0 by omega)
  have r₁ := Int.emod_lt_of_pos (j-i) hd
  have r₂ := Int.mul_ediv_add_emod (j-i) d
  rw [Int.mul_comm] at r₂
  have eq := periodInt per ((j-i)/d) (i+(j-i)%d)
  rw [show i+(j-i)%d+(j-i)/d*d = j by omega] at eq
  rw [eq]
  exact riseScale tr v h i (i+(j-i)%d) (by omega) (by change _ ≤ d-1; omega)


/- The mean. Our sums are over half-open intervals of arbitrary start.
We keep the factor of two and the period length on both sides to avoid
using division, including for half-integer means. -/

def sum (X : Profile) (a : Int) : Nat → Int
  | 0 => 0
  | n+1 => sum X a n + X (a+n)

theorem sumAppend (X : Profile) (a : Int) (m n : Nat) :
    sum X a (m+n) = sum X a m + sum X (a+m) n := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [← Nat.add_assoc, sum, sum, ih, Int.natCast_add,
        Int.add_assoc, Int.add_assoc]

theorem sumSlide (X : Profile) (a : Int) (n : Nat) :
    sum X (a+1) n = sum X a n - X a + X (a+n) := by
  induction n with
  | zero => simp [sum]; omega
  | succ n ih =>
    rw [sum, sum, ih, Int.natCast_succ,
        show a+1+(n:Int) = a+((n:Int)+1) by omega]
    omega

theorem sumPeriod {X : Profile} {d : Nat} (per : Periodic X d) (a : Int) :
    sum X a d = sum X 0 d := by
  have shift : ∀ i, sum X (i+1) d = sum X i d := by
    intro i
    rw [sumSlide, per]
    omega
  have many : ∀ i (n : Nat), sum X (i+n) d = sum X i d := by
    intro i n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Int.natCast_succ, ← Int.add_assoc, shift, ih]
  by_cases h : 0 ≤ a
  · have := many 0 a.toNat
    rwa [Int.toNat_of_nonneg h, Int.zero_add] at this
  · have := many a (-a).toNat
    rw [Int.toNat_of_nonneg (by omega), show a + -a = 0 by omega] at this
    exact this.symm

def peak (X : Profile) (i : Int) := 2*i + X i
def adj (x : Int) := x*x - x
def Up (X : Profile) := ∀ i, X (i+1) ≤ X i + 1

theorem fAtPeak {X I : Profile} (inv : Inverse X I) (dx : Down X) (i : Int) :
    F I (peak X i) = X i := by
  have h₀ := (inv (peak X i) i).mpr (by unfold peak; omega)
  have h₁ := inv (peak X i) (i-1)
  have h₂ := dx (i-1)
  rw [show i-1+1 = i by omega] at h₂
  unfold F peak at *
  omega

theorem fAfterPeak {X I : Profile} (inv : Inverse X I) (i r : Int)
    (hr : 0 < r) (hend : peak X i + r ≤ peak X (i+1)) :
    F I (peak X i+r) = X i + r - 2 := by
  have h₀ := inv (peak X i+r) i
  have h₁ := (inv (peak X i+r) (i+1)).mpr hend
  unfold F peak at *
  omega

/-- Section 4.1, local summation of each one-, two- or three-term piece.
The adjustment x²−x telescopes across successive pieces. -/
theorem pieceSum {X I : Profile} (inv : Inverse X I)
    (dx : Down X) (ux : Up X) (i : Int) :
    2 * sum (F I) (peak X i) (peak X (i+1)-peak X i).toNat =
      4*X i - 2 + adj (X (i+1)) - adj (X i) := by
  have d := dx i
  have u := ux i
  have base := fAtPeak inv dx i
  rcases show X (i+1) = X i-1 ∨ X (i+1) = X i ∨ X (i+1) = X i+1 by omega with
      h | h | h
  · rw [show (peak X (i+1)-peak X i).toNat = 1 by unfold peak; omega, h]
    simp only [sum, Int.natCast_zero, Int.add_zero, base, adj,
      Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  · have one := fAfterPeak inv i 1 (by decide) (by unfold peak; omega)
    rw [show (peak X (i+1)-peak X i).toNat = 2 by unfold peak; omega, h]
    simp only [sum, Int.natCast_zero, Int.natCast_succ, Int.add_zero, Int.zero_add, base, one]
    omega
  · have one := fAfterPeak inv i 1 (by decide) (by unfold peak; omega)
    have two := fAfterPeak inv i 2 (by decide) (by unfold peak; omega)
    rw [show (peak X (i+1)-peak X i).toNat = 3 by unfold peak; omega, h]
    simp only [sum, Int.natCast_zero, Int.natCast_succ, Int.add_zero, Int.zero_add,
      show (1:Int)+1 = 2 by decide, base, one, two, adj,
      Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    omega

theorem peakMonotone {X : Profile} (dx : Down X) (n : Nat) :
    peak X 0 ≤ peak X n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := dx n
    rw [Int.natCast_succ]
    unfold peak at *
    omega

/-- Sum consecutive complete pieces, retaining the boundary term. -/
theorem sumPieces {X I : Profile} (inv : Inverse X I)
    (dx : Down X) (ux : Up X) (n : Nat) :
    2 * sum (F I) (peak X 0) (peak X n - peak X 0).toNat =
      4*sum X 0 n - 2*(n : Int) + adj (X n) - adj (X 0) := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    have le := peakMonotone dx n
    have step : peak X n < peak X ((n:Int)+1) := by
      have := dx n
      unfold peak
      omega
    have pieces := pieceSum inv dx ux n
    rw [Int.natCast_succ, show (peak X ((n:Int)+1)-peak X 0).toNat =
        (peak X n - peak X 0).toNat + (peak X ((n:Int)+1)-peak X n).toNat by omega,
        sumAppend, show peak X 0 + ((peak X n - peak X 0).toNat : Int) =
        peak X n by omega, sum, Int.zero_add]
    omega

/-- A period of F has length twice the profile period. -/
theorem fSum {X I : Profile} {d : Nat} (inv : Inverse X I)
    (dx : Down X) (ux : Up X) (per : Periodic X d) :
    sum (F I) 0 (d+d) = 2*sum X 0 d - d := by
  have p := per 0
  rw [Int.zero_add] at p
  have h := sumPieces inv dx ux d
  have fp : Periodic (F I) (↑(d+d) : Int) := by
    rw [show (↑(d+d) : Int) = 2*(d:Int) by omega]
    exact fPeriod inv per
  rw [show (peak X d - peak X 0).toNat = d+d by unfold peak; omega,
      sumPeriod fp, p] at h
  omega

theorem sumQ (k : Int) (I : Profile) (n : Nat) :
    2 * sum (Q k I) 0 n = 3*k*(n:Int) - sum (F I) 0 n - sum (F I) k n := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    have h := twiceQ k I n
    simp only [sum, Int.natCast_succ, Int.mul_add, Int.mul_one, Int.zero_add,
      show k+(n : Int) = (n : Int)+k by omega]
    omega

theorem sumShift {X : Profile} {d : Int} (per : Periodic X d)
    (m : Nat) (a : Int) (n : Nat) :
    sum X (a+(m:Int)*d) n = sum X a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum, sum, ih, show a+(m:Int)*d+n = (a+n)+(m:Int)*d by omega,
        periodMultiple per]

/-- The mean identity in Section 4.1 after clearing the denominator 2d.
The hypotheses state exactly that the period is d, k = (2m+1)d,
the profile has steps of magnitude at most one, and I is its inverse. -/
theorem meanIdentity {X I : Profile} {d : Nat} {k : Int} (inv : Inverse X I)
    (dx : Down X) (ux : Up X) (per : Periodic X d) (m : Nat)
    (hk : k = (d : Int) + (m:Int)*(2*d)) :
    2 * sum (Q k I) 0 d = (3*k+1)*(d:Int) - 2*sum X 0 d := by
  have total := fSum inv dx ux per
  rw [sumAppend, Int.zero_add] at total
  have shifted := sumShift (fPeriod inv per) m d d
  rw [← hk] at shifted
  have q := sumQ k I d
  rw [Int.add_mul, Int.one_mul]
  omega

/- Constructing the inverse and the iterates. These lemmas remove the
inverse and trajectory assumptions in the constant-profile application. -/

theorem peakDist {X : Profile} (dx : Down X) {a b : Int} (h : a ≤ b) :
    b-a ≤ peak X b - peak X a := by
  have aux : ∀ n : Nat, (n : Int) ≤ peak X (a+n) - peak X a := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := dx (a+n)
      rw [Int.natCast_succ, ← Int.add_assoc]
      unfold peak at *
      omega
  have := aux (b-a).toNat
  rwa [Int.toNat_of_nonneg (by omega), show a+(b-a) = b by omega] at this

/-- Scan forward from a point immediately to the left of a candidate.
The natural-number argument bounds the number of steps. -/
def scan (X : Profile) (t : Int) : Nat → Int → Int
  | 0, a => a
  | n+1, a => if t ≤ peak X (a+1) then a+1 else scan X t n (a+1)

theorem scanCorrect (X : Profile) (t : Int) (n : Nat) (a : Int)
    (h₀ : peak X a < t) (h₁ : t ≤ peak X (a+n)) :
    peak X (scan X t n a - 1) < t ∧ t ≤ peak X (scan X t n a) := by
  induction n generalizing a with
  | zero =>
    simp at h₁
    omega
  | succ n ih =>
    rw [scan]
    split
    · rename_i h
      rw [show a+1-1 = a by omega]
      exact ⟨h₀, h⟩
    · exact ih (a+1) (by omega) (by rw [show a+1+(n:Int) = a+↑(n+1) by omega]; exact h₁)

/-- A constructive inverse. The left and right endpoints of the search are
min(0,t−p₀−1) and max(0,t−p₀), respectively. -/
def inverseOf (X : Profile) (t : Int) :=
  let a := min 0 (t-peak X 0-1)
  let b := max 0 (t-peak X 0)
  scan X t (b-a).toNat a

theorem inverseCorrect {X : Profile} (dx : Down X) : Inverse X (inverseOf X) := by
  intro t i
  let a := min 0 (t-peak X 0-1)
  let b := max 0 (t-peak X 0)
  have ha : a ≤ 0 := by unfold a; omega
  have hb : 0 ≤ b := by unfold b; omega
  have ha' := peakDist dx ha
  have hb' := peakDist dx hb
  have a₀ : a ≤ t-peak X 0-1 := by unfold a; omega
  have b₀ : t-peak X 0 ≤ b := by unfold b; omega
  have z := scanCorrect X t (b-a).toNat a (by omega) (by
    rw [show a+↑(b-a).toNat = b by omega]
    omega)
  change peak X (inverseOf X t - 1) < t ∧ t ≤ peak X (inverseOf X t) at z
  change inverseOf X t ≤ i ↔ t ≤ peak X i
  constructor
  · intro h
    have := peakDist dx h
    omega
  · intro h
    by_cases h' : i ≤ inverseOf X t - 1
    · have := peakDist dx h'
      omega
    · omega

theorem qUp {X I : Profile} (inv : Inverse X I) (dx : Down X)
    (k : Int) : Up (Q k I) := by
  intro i
  have h₀ := invStep inv dx i
  have h₁ := invStep inv dx (i+k)
  rw [show i+k+1 = i+1+k by omega] at h₁
  unfold Q
  omega

def iterate (k c : Int) : Nat → Profile
  | 0 => fun _ => c
  | h+1 => Q k (inverseOf (iterate k c h))

theorem iterateStep (k c : Int) (h : Nat) :
    Down (iterate k c h) ∧ Up (iterate k c h) := by
  induction h with
  | zero =>
    constructor <;> intro i <;> simp only [iterate] <;> omega
  | succ h ih =>
    rw [iterate]
    exact ⟨qDown (inverseCorrect ih.1) k, qUp (inverseCorrect ih.1) ih.1 k⟩

theorem trajectoryExists (k c : Int) :
    Trajectory k (iterate k c) (fun h => inverseOf (iterate k c h)) where
  flat := by intros; rfl
  inverse h := inverseCorrect (iterateStep k c h).1
  update _ := rfl

/-- Unconditional oscillation bound for the explicitly constructed iterates. -/
theorem constantOscillation (k c : Int) (v m : Nat)
    (hk : k = (2:Int)^v + (m : Int)*(2*2^v)) (h : Nat) (i j : Int) :
    iterate k c h j - iterate k c h i ≤ 2*(v : Int) :=
  oscillation (trajectoryExists k c) v m hk h i j

end SolvedMath.Golden
