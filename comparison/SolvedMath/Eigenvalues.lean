import Std

/-!
# Arithmetic certificates for paper 03, Sections 2–4

Exact integer proofs for the local vectors, the coupled two-vector test,
the near-integer obstruction and the power comparisons. The unnormalized
form in Section 3 avoids square roots. Integer coefficients cover rational
combinations by clearing denominators. The passage to real combinations,
graph arguments, spectral min-max theorem, logarithms and real powers
remain in the manuscript. This file does not formalize the graph theorem.
-/
namespace SolvedMath.Eigenvalues
set_option exponentiation.threshold 1024

local macro "expandZ" : tactic => `(tactic|
  (simp only [Int.pow_succ, Int.pow_zero, Int.add_mul, Int.sub_mul, Int.mul_sub,
    Int.mul_add, Int.one_mul, Int.mul_one, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
   <;> try simp only [← Int.mul_assoc]
   all_goals omega))

private theorem sq (x : Int) : 0 ≤ x^2 := by
  by_cases h : 0 ≤ x
  · exact Int.pow_nonneg h
  have hs := Int.mul_nonneg (a := -x) (b := -x) (by omega) (by omega)
  rw [Int.neg_mul_neg] at hs
  simpa only [Int.pow_succ, Int.pow_zero, Int.one_mul] using hs

/-- Star on m leaves, with the integer vector (m,-1,...,-1). -/
theorem starEnergy (m : Int) :
    m * (m + 1)^2 = (m + 1) * (m^2 + m) := by expandZ

/-- Section 2, Lemma 2. Energy from the selected edges for
    (k,-k,-1,1), written as the base energy plus a surplus of 2k. -/
theorem pairEnergy (k : Int) :
    (2*k)^2 + 2*(k-2)*k^2 + 2*(k+1)^2 =
      (k+1)*(2*(k^2+1)) + 2*k := by expandZ

/-- In Lemma 2 write k - λ = d/s. The inequality from a low-degree
    neighbor would imply s² ≤ d ((k+1)s-d), which is impossible. -/
theorem neighborObstruction (k d s : Int) (hk : 3 ≤ k) (hd : 0 ≤ d)
    (hs : 0 < s) (h : 2*k*d < s) :
    (k-1)*s*(k*s-d) + (k-1)*s^2 < (k*s-d)^2 := by
  have h₁ : (k+1)*d < s := by
    have := Int.mul_le_mul_of_nonneg_right (show k+1 ≤ 2*k by omega) hd
    omega
  have h₂ := Int.mul_lt_mul_of_pos_right h₁ hs
  have h₃ : (k*s-d)^2 - ((k-1)*s*(k*s-d) + (k-1)*s^2) =
      s*s - (k+1)*d*s + d^2 := by expandZ
  have := sq d
  omega

/-- Section 3, after clearing denominators in the two inequalities
    forced by an edge between complete components. -/
theorem incompatibleLosses (t s u v : Int) (ht : t < s)
    (hu : 0 < u) (hv : 0 < v) (h₁ : s*v < t*u) (h₂ : s*u < t*v) : False := by
  have := Int.mul_lt_mul_of_pos_right ht hu
  have := Int.mul_lt_mul_of_pos_right ht hv
  omega

/-- The strict clique-coordinate comparison (1-c)/(k+1)>c for c=1/(2k). -/
theorem cliqueCoordinate (k : Int) (hk : 3 ≤ k) : k+1 < 2*k-1 := by omega

/-- Completion of the square for an arbitrary integer two-by-two form. -/
theorem quadratic (a b c x y : Int) (ha : 0 < a) (hd : 0 ≤ a*c-b^2) :
    0 ≤ a*x^2 - 2*b*x*y + c*y^2 := by
  have hid : a*(a*x^2 - 2*b*x*y + c*y^2) =
      (a*x-b*y)^2 + (a*c-b^2)*y^2 := by expandZ
  apply Int.le_of_mul_le_mul_left _ ha
  rw [Int.mul_zero, hid]
  exact Int.add_nonneg (sq _) (Int.mul_nonneg hd (sq _))

/-- Squared norm of the clique vector. -/
def F (k : Int) := k^2 + k

/-- Leading entry of the matrix for the excess after multiplication by 2k. -/
def A (k : Int) := 2*k*k^2 - F k

/-- Determinant with Z the other squared norm, E its surplus over
    k+1 times Z, and h its coordinate at the boundary endpoint. -/
def determinant (k Z E h : Int) :=
  A k * (2*k*(E+h^2)-Z) - (2*k*k*h)^2

theorem leadingBound (k : Int) (hk : 3 ≤ k) : 2*F k ≤ A k := by
  have id : A k - 2*F k = k*(2*(k-3)^2 + 9*(k-3) + 6) := by
    unfold A F
    expandZ
  have hs := sq (k-3)
  have := Int.mul_nonneg (show 0 ≤ k by omega)
    (show 0 ≤ 2*(k-3)^2 + 9*(k-3) + 6 by omega)
  omega

/-- Section 3, case 3 of the lemma. The worst endpoint has |h|=k. -/
theorem pairDeterminantIdentity (k h : Int) :
    determinant k (2*(k^2+1)) (2*k) h =
      2*k*(k+1)*(k^3-3*k^2+1) + 2*k*F k*(k^2-h^2) := by
  unfold determinant A F
  expandZ

theorem pairDeterminant (k h : Int) (hk : 3 ≤ k) (hh : h^2 ≤ k^2) :
    0 < determinant k (2*(k^2+1)) (2*k) h := by
  have hf : 0 < F k := by unfold F; have := sq k; omega
  have h₀ := Int.mul_nonneg (sq k) (show 0 ≤ k-3 by omega)
  have h₁ : k^3-3*k^2+1 = k^2*(k-3)+1 := by expandZ
  have hp : 0 < k^3-3*k^2+1 := by omega
  rw [pairDeterminantIdentity]
  have h₂ := Int.mul_pos (Int.mul_pos (show 0 < 2*k by omega)
    (show 0 < k+1 by omega)) hp
  have h₃ := Int.mul_nonneg
    (Int.mul_nonneg (show 0 ≤ 2*k by omega) (show 0 ≤ F k by omega))
    (show 0 ≤ k^2-h^2 by omega)
  omega

/-- Section 3, case 2, valid with any nonnegative squared norm Z and
    surplus at least Z (we use the lower bound E=Z). -/
theorem starDeterminant (k Z h : Int) (hk : 3 ≤ k) (hh : h^2 ≤ Z) :
    0 ≤ determinant k Z Z h := by
  have hf : 0 ≤ F k := by unfold F; have := sq k; omega
  have hA := leadingBound k hk
  have hz := sq h
  have id : determinant k Z Z h =
      (A k - 2*F k)*(2*k-1)*Z + 2*F k*(k-1)*Z + 2*k*F k*(Z-h^2) := by
    unfold determinant A F
    expandZ
  rw [id]
  apply Int.add_nonneg
  · apply Int.add_nonneg
    · exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    · exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  · exact Int.mul_nonneg (Int.mul_nonneg (by omega) hf) (by omega)

/-- Both cases give the full two-variable inequality for every integer
    combination, including the otherwise dangerous boundary coupling. -/
theorem boundaryPlane (k Z E h x y : Int) (hk : 3 ≤ k)
    (cases : (E = Z ∧ h^2 ≤ Z) ∨ (Z = 2*(k^2+1) ∧ E = 2*k ∧ h^2 ≤ k^2)) :
    F k*x^2 + Z*y^2 ≤ 2*k*(E*y^2 + (k*x-h*y)^2) := by
  have hf : 0 < F k := by unfold F; have := sq k; omega
  have ha := leadingBound k hk
  have hd : 0 ≤ determinant k Z E h := by
    rcases cases with ⟨rfl, hnorm⟩ | ⟨rfl, rfl, hnorm⟩
    · exact starDeterminant _ _ _ hk hnorm
    · exact Int.le_of_lt (pairDeterminant _ _ hk hnorm)
  have hq := quadratic (A k) (2*k*k*h) (2*k*(E+h^2)-Z) x y (by omega) hd
  have id : A k*x^2 - 2*(2*k*k*h)*x*y + (2*k*(E+h^2)-Z)*y^2 =
      2*k*(E*y^2 + (k*x-h*y)^2) - (F k*x^2 + Z*y^2) := by
    unfold A F
    expandZ
  omega


/-- Integer witness for u/v ≤ 2^(p/s) and (p/s)^2 ≤ w/z.
    The usual interpretation by monotonicity of real powers is external. -/
def Fits (u v w z p s : Nat) : Prop :=
  0 < v ∧ 0 < z ∧ 0 < s ∧ u^s ≤ 2^p*v^s ∧ p^2*z ≤ w*s^2

instance (u v w z p s : Nat) : Decidable (Fits u v w z p s) := by
  unfold Fits
  infer_instance

/-- All eight strict comparisons of Section 4, expressed with positive
    integer denominators. -/
theorem eightComparisons :
    (5^3 < (2:Nat)^7 ∧ 7^2 < 6*3^2) ∧
    (6^5 < (2:Nat)^13 ∧ 13^2 < 7*5^2) ∧
    (7^11 < (2:Nat)^31 ∧ 31^2 < 8*11^2) ∧
    (11^13 < (2:Nat)^45 ∧ 45^2 < 12*13^2) ∧
    (179^37 < (2:Nat)^117 * 20^37 ∧ 117^2 < 10*37^2) ∧
    (9^100 < (2:Nat)^317 ∧ 317^2*20 < 201*100^2) ∧
    (199^19 < (2:Nat)^63 * 20^19 ∧ 63^2 < 11*19^2) ∧
    (10^31 < (2:Nat)^103 ∧ 103^2*20 < 221*31^2) := by decide

/-- A discrete alternative to the logarithmic derivative in Section 4. -/
private theorem squarePower (n : Nat) (h : 6 ≤ n) : (n+1)^2 ≤ 2^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : 6 ≤ n
    · have prev := ih hn
      have hsq := Nat.mul_le_mul hn hn
      rw [Nat.pow_succ 2 n]
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add,
        Nat.mul_one] at prev ⊢
      omega
    · have : n = 5 := by omega
      subst n
      decide

private theorem bracket (k : Nat) (h : 35 ≤ k) :
    ∃ n : Nat, 6 ≤ n ∧ n^2 ≤ k+1 ∧ k+1 < (n+1)^2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk : 35 ≤ k
    · obtain ⟨n, hn, hl, hu⟩ := ih hk
      by_cases next : k+2 < (n+1)^2
      · exact ⟨n, hn, by omega, next⟩
      · refine ⟨n+1, by omega, by omega, ?_⟩
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add,
          Nat.mul_one] at hu ⊢
        omega
    · have : k = 34 := by omega
      subst k
      exact ⟨6, by decide⟩

/-- Every positive ceiling k except 9 and 10 admits an exponent p/s
    between log₂ k and √(k+1), certified entirely with integer powers. -/
theorem ordinaryPowers (k : Nat) (hk : 1 ≤ k) (h₉ : k ≠ 9) (h₁₀ : k ≠ 10) :
    ∃ p s : Nat, Fits k 1 (k+1) 1 p s := by
  by_cases high : 35 ≤ k
  · obtain ⟨n, hn, hl, hu⟩ := bracket k high
    have upper := squarePower n hn
    refine ⟨n, 1, by decide, by decide, by decide, ?_, ?_⟩
    · simp only [Nat.pow_one, Nat.mul_one]; omega
    · simp only [Nat.one_pow, Nat.mul_one]; exact hl
  have choices : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨
      k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨
      k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨
      k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 34 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 1, by decide⟩
  · exact ⟨1, 1, by decide⟩
  · exact ⟨2, 1, by decide⟩
  · exact ⟨2, 1, by decide⟩
  · exact ⟨7, 3, by decide⟩
  · exact ⟨13, 5, by decide⟩
  · exact ⟨31, 11, by decide⟩
  · exact ⟨3, 1, by decide⟩
  · exact ⟨45, 13, by decide⟩
  · exact ⟨18, 5, by decide⟩
  · exact ⟨26, 7, by decide⟩
  · exact ⟨23, 6, by decide⟩
  · exact ⟨4, 1, by decide⟩
  · exact ⟨4, 1, by decide⟩
  · exact ⟨21, 5, by decide⟩
  · exact ⟨13, 3, by decide⟩
  · exact ⟨13, 3, by decide⟩
  · exact ⟨9, 2, by decide⟩
  · exact ⟨9, 2, by decide⟩
  · exact ⟨9, 2, by decide⟩
  · exact ⟨14, 3, by decide⟩
  · exact ⟨5, 1, by decide⟩
  · exact ⟨5, 1, by decide⟩
  · exact ⟨5, 1, by decide⟩
  · exact ⟨5, 1, by decide⟩
  · exact ⟨5, 1, by decide⟩
  · exact ⟨5, 1, by decide⟩
  · exact ⟨5, 1, by decide⟩
  · exact ⟨5, 1, by decide⟩
  · exact ⟨5, 1, by decide⟩
  · exact ⟨11, 2, by decide⟩
  · exact ⟨11, 2, by decide⟩

/-- Section 4, both sides of the near-integer split for k=9 and k=10.
    Here the bounds are used directly with c=1/(2k). -/
theorem exceptionalPowers (k : Nat) (h : k = 9 ∨ k = 10) :
    (∃ p s : Nat, Fits (2*k*k - 1) (2*k) (k+1) 1 p s) ∧
    (∃ p s : Nat, Fits k 1 (2*k*(k+1)+1) (2*k) p s) := by
  rcases h with rfl | rfl
  · exact ⟨⟨117,37,by decide⟩, ⟨317,100,by decide⟩⟩
  · exact ⟨⟨63,19,by decide⟩, ⟨103,31,by decide⟩⟩

end SolvedMath.Eigenvalues
