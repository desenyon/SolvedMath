/- Statement targets for paper 06. Only the challenge contains proof holes.
   See SolvedMath/Golden.lean for the proofs, and README.md for scope. -/
import Std

namespace SolvedMath.Golden

abbrev Profile := Int → Int

def Inverse (X I : Profile) : Prop :=
  ∀ t i, I t ≤ i ↔ t ≤ 2 * i + X i

def Counts (Y N : Profile) : Prop :=
  ∀ t i, 0 ≤ t → 0 ≤ i → (N t ≤ i ↔ t ≤ 2 * i + Y i)

def Down (X : Profile) : Prop := ∀ i, X i - 1 ≤ X (i+1)

def F (I : Profile) (t : Int) := t - 2 * I t

def Q (k : Int) (I : Profile) (t : Int) := k - t + I t + I (t + k)

theorem twiceQ (k : Int) (I : Profile) (t : Int) :
    2 * Q k I t = 3*k - F I t - F I (t+k) := by sorry

theorem sandwich {Y N L H A B : Profile} {a b k t : Int}
    (hy : Counts Y N) (ha : Inverse L A) (hb : Inverse H B)
    (hN : ∀ i, 0 ≤ i → 0 ≤ N i) (dY : Down Y) (dL : Down L)
    (hk : 0 ≤ k) (ha0 : 0 ≤ a) (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i ≤ b → 0 ≤ L i ∧ L i ≤ Y i ∧ Y i ≤ H i ∧ H i ≤ k)
    (ht₀ : 2*a+k ≤ t) (ht₁ : t ≤ 2*b) :
    B t ≤ N t ∧ N t ≤ A t := by sorry

theorem transfer {Y N L H A B : Profile} {a b k n : Int}
    (hy : Counts Y N) (ha : Inverse L A) (hb : Inverse H B)
    (hN : ∀ i, 0 ≤ i → 0 ≤ N i) (dY : Down Y) (dL : Down L)
    (hk : 0 ≤ k) (ha0 : 0 ≤ a)
    (h : ∀ i, a ≤ i → i ≤ b → 0 ≤ L i ∧ L i ≤ Y i ∧ Y i ≤ H i ∧ H i ≤ k)
    (eq : Y n = Q k N n) (h₀ : 2*a+k ≤ n) (h₁ : n ≤ 2*b-k) :
    Q k B n ≤ Y n ∧ Y n ≤ Q k A n := by sorry

theorem overlapping (k p : Int) (hk : 0 ≤ k) :
    2 * ((3*p-1)*k) + k = (3*(2*p)-1)*k ∧
    2 * ((6*p+1)*k) - k = (6*(2*p)+1)*k ∧
    (3*(2*p)-1)*k ≤ (6*p+1)*k := by sorry

def Periodic (X : Profile) (d : Int) := ∀ i, X (i+d) = X i

theorem fPeriod {X I : Profile} {d : Int} (inv : Inverse X I)
    (per : Periodic X d) : Periodic (F I) (2*d) := by sorry

theorem periodMultiple {X : Profile} {d : Int} (per : Periodic X d)
    (m : Nat) (t : Int) : X (t + (m : Int)*d) = X t := by sorry

theorem qPeriod {X I : Profile} {d k : Int} (inv : Inverse X I)
    (per : Periodic X d) (m : Nat) (hk : k = d + (m : Int)*(2*d)) :
    Periodic (Q k I) d := by sorry

theorem invMono {X I : Profile} (inv : Inverse X I) {t t' : Int}
    (h : t ≤ t') : I t ≤ I t' := by sorry

theorem invStep {X I : Profile} (inv : Inverse X I) (dx : Down X)
    (t : Int) : I (t+1) ≤ I t + 1 := by sorry

theorem invDist {X I : Profile} (inv : Inverse X I) (dx : Down X)
    {t t' : Int} (h : t ≤ t') : I t' - I t ≤ t' - t := by sorry

theorem fBounds {X I : Profile} (inv : Inverse X I) (t : Int) :
    X (I t-1)-1 ≤ F I t ∧ F I t ≤ X (I t) := by sorry

theorem qDown {X I : Profile} (inv : Inverse X I) (k : Int) :
    Down (Q k I) := by sorry

def Rise (X : Profile) (d c : Int) : Prop :=
  ∀ i j, i ≤ j → j-i ≤ d → X j - X i ≤ c

def Fall (X : Profile) (d c : Int) : Prop :=
  ∀ i j, i ≤ j → j-i ≤ d → X i - X j ≤ c

theorem fRise {X I : Profile} {d c : Int} (inv : Inverse X I)
    (hc : 0 ≤ c) (r : Rise X (d/2) c) : Rise (F I) d (1+c) := by sorry

theorem fFall {X I : Profile} {d c : Int} (inv : Inverse X I)
    (dx : Down X) (hc : 0 ≤ c) (r : Fall X (d-1) c) :
    Fall (F I) d (1+c) := by sorry

theorem qFall {X I : Profile} {d c : Int} (inv : Inverse X I)
    (k : Int) (hc : 0 ≤ c) (r : Rise X (d/2) c) :
    Fall (Q k I) d (1+c) := by sorry

theorem qRise {X I : Profile} {d c : Int} (inv : Inverse X I) (dx : Down X)
    (k : Int) (hc : 0 ≤ c) (r : Fall X (d-1) c) :
    Rise (Q k I) d (1+c) := by sorry

structure Trajectory (k : Int) (X I : Nat → Profile) : Prop where
  flat : ∀ i j, X 0 i = X 0 j
  inverse : ∀ h, Inverse (X h) (I h)
  update : ∀ h, X (h+1) = Q k (I h)

theorem riseScale {k : Int} {X I : Nat → Profile} (tr : Trajectory k X I)
    (s h : Nat) : Rise (X h) ((2 : Int)^s-1) (2*(s : Int)) := by sorry

theorem periodInt {X : Profile} {d : Int} (per : Periodic X d) (m t : Int) :
    X (t+m*d) = X t := by sorry

theorem oscillation {k : Int} {X I : Nat → Profile} (tr : Trajectory k X I)
    (v m : Nat) (hk : k = (2:Int)^v + (m : Int)*(2*2^v))
    (h : Nat) (i j : Int) : X h j - X h i ≤ 2*(v : Int) := by sorry

def sum (X : Profile) (a : Int) : Nat → Int
  | 0 => 0
  | n+1 => sum X a n + X (a+n)

theorem sumAppend (X : Profile) (a : Int) (m n : Nat) :
    sum X a (m+n) = sum X a m + sum X (a+m) n := by sorry

theorem sumSlide (X : Profile) (a : Int) (n : Nat) :
    sum X (a+1) n = sum X a n - X a + X (a+n) := by sorry

theorem sumPeriod {X : Profile} {d : Nat} (per : Periodic X d) (a : Int) :
    sum X a d = sum X 0 d := by sorry

def peak (X : Profile) (i : Int) := 2*i + X i

def adj (x : Int) := x*x - x

def Up (X : Profile) := ∀ i, X (i+1) ≤ X i + 1

theorem fAtPeak {X I : Profile} (inv : Inverse X I) (dx : Down X) (i : Int) :
    F I (peak X i) = X i := by sorry

theorem fAfterPeak {X I : Profile} (inv : Inverse X I) (i r : Int)
    (hr : 0 < r) (hend : peak X i + r ≤ peak X (i+1)) :
    F I (peak X i+r) = X i + r - 2 := by sorry

theorem pieceSum {X I : Profile} (inv : Inverse X I)
    (dx : Down X) (ux : Up X) (i : Int) :
    2 * sum (F I) (peak X i) (peak X (i+1)-peak X i).toNat =
      4*X i - 2 + adj (X (i+1)) - adj (X i) := by sorry

theorem peakMonotone {X : Profile} (dx : Down X) (n : Nat) :
    peak X 0 ≤ peak X n := by sorry

theorem sumPieces {X I : Profile} (inv : Inverse X I)
    (dx : Down X) (ux : Up X) (n : Nat) :
    2 * sum (F I) (peak X 0) (peak X n - peak X 0).toNat =
      4*sum X 0 n - 2*(n : Int) + adj (X n) - adj (X 0) := by sorry

theorem fSum {X I : Profile} {d : Nat} (inv : Inverse X I)
    (dx : Down X) (ux : Up X) (per : Periodic X d) :
    sum (F I) 0 (d+d) = 2*sum X 0 d - d := by sorry

theorem sumQ (k : Int) (I : Profile) (n : Nat) :
    2 * sum (Q k I) 0 n = 3*k*(n:Int) - sum (F I) 0 n - sum (F I) k n := by sorry

theorem sumShift {X : Profile} {d : Int} (per : Periodic X d)
    (m : Nat) (a : Int) (n : Nat) :
    sum X (a+(m:Int)*d) n = sum X a n := by sorry

theorem meanIdentity {X I : Profile} {d : Nat} {k : Int} (inv : Inverse X I)
    (dx : Down X) (ux : Up X) (per : Periodic X d) (m : Nat)
    (hk : k = (d : Int) + (m:Int)*(2*d)) :
    2 * sum (Q k I) 0 d = (3*k+1)*(d:Int) - 2*sum X 0 d := by sorry

theorem peakDist {X : Profile} (dx : Down X) {a b : Int} (h : a ≤ b) :
    b-a ≤ peak X b - peak X a := by sorry

def scan (X : Profile) (t : Int) : Nat → Int → Int
  | 0, a => a
  | n+1, a => if t ≤ peak X (a+1) then a+1 else scan X t n (a+1)

theorem scanCorrect (X : Profile) (t : Int) (n : Nat) (a : Int)
    (h₀ : peak X a < t) (h₁ : t ≤ peak X (a+n)) :
    peak X (scan X t n a - 1) < t ∧ t ≤ peak X (scan X t n a) := by sorry

def inverseOf (X : Profile) (t : Int) :=
  let a := min 0 (t-peak X 0-1)
  let b := max 0 (t-peak X 0)
  scan X t (b-a).toNat a

theorem inverseCorrect {X : Profile} (dx : Down X) : Inverse X (inverseOf X) := by sorry

theorem qUp {X I : Profile} (inv : Inverse X I) (dx : Down X)
    (k : Int) : Up (Q k I) := by sorry

def iterate (k c : Int) : Nat → Profile
  | 0 => fun _ => c
  | h+1 => Q k (inverseOf (iterate k c h))

theorem iterateStep (k c : Int) (h : Nat) :
    Down (iterate k c h) ∧ Up (iterate k c h) := by sorry

theorem trajectoryExists (k c : Int) :
    Trajectory k (iterate k c) (fun h => inverseOf (iterate k c h)) := by sorry

theorem constantOscillation (k c : Int) (v m : Nat)
    (hk : k = (2:Int)^v + (m : Int)*(2*2^v)) (h : Nat) (i j : Int) :
    iterate k c h j - iterate k c h i ≤ 2*(v : Int) := by sorry

end SolvedMath.Golden
