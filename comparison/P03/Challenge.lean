/- Statement targets for paper 03. Only the challenge contains proof holes.
   See SolvedMath/Eigenvalues.lean for the proofs, and README.md for scope. -/
import Std

namespace SolvedMath.Eigenvalues

set_option exponentiation.threshold 1024

theorem starEnergy (m : Int) :
    m * (m + 1)^2 = (m + 1) * (m^2 + m) := by sorry

theorem pairEnergy (k : Int) :
    (2*k)^2 + 2*(k-2)*k^2 + 2*(k+1)^2 =
      (k+1)*(2*(k^2+1)) + 2*k := by sorry

theorem neighborObstruction (k d s : Int) (hk : 3 ≤ k) (hd : 0 ≤ d)
    (hs : 0 < s) (h : 2*k*d < s) :
    (k-1)*s*(k*s-d) + (k-1)*s^2 < (k*s-d)^2 := by sorry

theorem incompatibleLosses (t s u v : Int) (ht : t < s)
    (hu : 0 < u) (hv : 0 < v) (h₁ : s*v < t*u) (h₂ : s*u < t*v) : False := by sorry

theorem cliqueCoordinate (k : Int) (hk : 3 ≤ k) : k+1 < 2*k-1 := by sorry

theorem quadratic (a b c x y : Int) (ha : 0 < a) (hd : 0 ≤ a*c-b^2) :
    0 ≤ a*x^2 - 2*b*x*y + c*y^2 := by sorry

def F (k : Int) := k^2 + k

def A (k : Int) := 2*k*k^2 - F k

def determinant (k Z E h : Int) :=
  A k * (2*k*(E+h^2)-Z) - (2*k*k*h)^2

theorem leadingBound (k : Int) (hk : 3 ≤ k) : 2*F k ≤ A k := by sorry

theorem pairDeterminantIdentity (k h : Int) :
    determinant k (2*(k^2+1)) (2*k) h =
      2*k*(k+1)*(k^3-3*k^2+1) + 2*k*F k*(k^2-h^2) := by sorry

theorem pairDeterminant (k h : Int) (hk : 3 ≤ k) (hh : h^2 ≤ k^2) :
    0 < determinant k (2*(k^2+1)) (2*k) h := by sorry

theorem starDeterminant (k Z h : Int) (hk : 3 ≤ k) (hh : h^2 ≤ Z) :
    0 ≤ determinant k Z Z h := by sorry

theorem boundaryPlane (k Z E h x y : Int) (hk : 3 ≤ k)
    (cases : (E = Z ∧ h^2 ≤ Z) ∨ (Z = 2*(k^2+1) ∧ E = 2*k ∧ h^2 ≤ k^2)) :
    F k*x^2 + Z*y^2 ≤ 2*k*(E*y^2 + (k*x-h*y)^2) := by sorry

def Fits (u v w z p s : Nat) : Prop :=
  0 < v ∧ 0 < z ∧ 0 < s ∧ u^s ≤ 2^p*v^s ∧ p^2*z ≤ w*s^2

instance (u v w z p s : Nat) : Decidable (Fits u v w z p s) := by
  unfold Fits
  infer_instance

theorem eightComparisons :
    (5^3 < (2:Nat)^7 ∧ 7^2 < 6*3^2) ∧
    (6^5 < (2:Nat)^13 ∧ 13^2 < 7*5^2) ∧
    (7^11 < (2:Nat)^31 ∧ 31^2 < 8*11^2) ∧
    (11^13 < (2:Nat)^45 ∧ 45^2 < 12*13^2) ∧
    (179^37 < (2:Nat)^117 * 20^37 ∧ 117^2 < 10*37^2) ∧
    (9^100 < (2:Nat)^317 ∧ 317^2*20 < 201*100^2) ∧
    (199^19 < (2:Nat)^63 * 20^19 ∧ 63^2 < 11*19^2) ∧
    (10^31 < (2:Nat)^103 ∧ 103^2*20 < 221*31^2) := by sorry

theorem ordinaryPowers (k : Nat) (hk : 1 ≤ k) (h₉ : k ≠ 9) (h₁₀ : k ≠ 10) :
    ∃ p s : Nat, Fits k 1 (k+1) 1 p s := by sorry

theorem exceptionalPowers (k : Nat) (h : k = 9 ∨ k = 10) :
    (∃ p s : Nat, Fits (2*k*k - 1) (2*k) (k+1) 1 p s) ∧
    (∃ p s : Nat, Fits k 1 (2*k*(k+1)+1) (2*k) p s) := by sorry

end SolvedMath.Eigenvalues
