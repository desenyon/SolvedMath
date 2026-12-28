module
public import N.Greedy
public import N.Moment

@[expose] public section
noncomputable section
namespace Binary
open Module Set
open scoped Classical

def Density {V : Type} (M : Matroid V) (p : ℕ) :=
  ∀ S ⊆ M.E, 2 ≤ (M.eRk S).toNat → S.ncard ≤ 1+p*((M.eRk S).toNat-1)

def budget (d b : ℕ) := 2^d / b + 1 + 2^b + 1

theorem upper {b d : ℕ} (a : 0 < b) :
    Density (geom (Space d)) (budget d b) ∧
      Layers (geom (Space d)) (geom (Space d)).E (budget d b - 1) := by
  have u := point_count (Space d)
  rw [dimension] at u
  have e := Nat.lt_mul_div_succ (2^d) a
  rw [mul_comm b] at e
  constructor
  · intro S h z
    by_cases c : ((geom (Space d)).eRk S).toNat ≤ b
    · have w := (subset_size h).trans (Nat.pow_le_pow_right (by decide) c)
      have t := Nat.mul_le_mul_left (budget d b) (show 1 ≤ ((geom (Space d)).eRk S).toNat-1 by omega)
      rw [mul_one] at t
      have z' : 2^b ≤ budget d b :=
        (Nat.le_add_left _ _).trans (Nat.le_succ _)
      exact (Nat.le_succ _).trans (w.trans (z'.trans (t.trans (Nat.le_add_left _ _))))
    have y := Set.ncard_le_ncard h
    have w := Nat.mul_le_mul (show 2^d / b + 1 ≤ budget d b from (Nat.le_add_right _ _).trans (Nat.le_succ _))
      (show b ≤ ((geom (Space d)).eRk S).toNat-1 by omega)
    omega
  have t := Nat.mul_le_mul_left (2^d / b + 1) (show b ≤ b+1 from Nat.le_succ b)
  have p : 0 < 2^b := by positivity
  exact greedy (Subset.rfl) (2^d / b+1) b (by omega)

theorem pow_large (g : ℕ) (w : 8 ≤ g) : 3*g^2 ≤ 2^g := by
  induction g, w using Nat.le_induction with
  | base => decide
  | succ g h ih =>
    rw [pow_succ 2 g]
    nlinarith

variable {d g m : ℕ}

structure Range (d g m : ℕ) : Prop where
  big : 2 ≤ m
  many : 4*m^2 ≤ g
  low : m*g ≤ d
  high : d < m*(g+1)

theorem from_size (a : 2 ≤ m) (h : 4*m^3 ≤ d) : Range d (d/m) m := by
  have p : 0 < m := by omega
  exact ⟨a,(Nat.le_div_iff_mul_le p).mpr (by nlinarith),
    Nat.mul_div_le _ _,Nat.lt_mul_div_succ d p⟩

theorem Range.eight (h : Range d g m) : 8 ≤ g := by nlinarith [h.big,h.many]

theorem Range.below (h : Range d g m) : 0 < d-g := by
  have e := Nat.mul_le_mul_right g h.big
  have f := h.low
  have a := h.eight
  omega

theorem Range.quad (h : Range d g m) : 2*m*d ≤ g^2 := by
  have w : g+1 ≤ 2*g := by have := h.eight; omega
  calc
    _ ≤ 2*m*(m*(g+1)) := Nat.mul_le_mul_left _ h.high.le
    _ ≤ 2*m*(m*(2*g)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ w)
    _ = 4*m^2*g := by ring
    _ ≤ g^2 := by simpa [pow_two] using Nat.mul_le_mul_right g h.many

theorem budget_size (h : Range d g m) :
    (m-1)*d*budget d (d-g) ≤ (m+1)*2^d := by
  let b := d-g
  have a := h.below
  have z := h.big
  have s := h.low
  have e : (m-1)*d ≤ m*b := by
    unfold b
    rw [Nat.sub_mul,Nat.mul_sub,one_mul]
    omega
  have b1 : (m-1)*d * (2^d / b) ≤ m*2^d := by
    refine (Nat.mul_le_mul_right _ e).trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  have b2 : (m-1)*d*(2^b+2) ≤ 2^d := by
    have r : 3*((m-1)*d) ≤ 2^g := by
      have p := h.quad
      have l := Nat.mul_le_mul_right d (Nat.sub_le m 1)
      exact le_trans (by nlinarith : 3*((m-1)*d) ≤ 3*g^2) (pow_large g h.eight)
    have u : 2^b + 2 ≤ 3*2^b := by have : 0 < 2^b := by positivity
                                   omega
    refine (Nat.mul_le_mul_left _ u).trans ?_
    rw [← mul_assoc,mul_comm _ 3]
    apply (Nat.mul_le_mul_right _ r).trans
    rw [← pow_add,show g+b = d by unfold b;omega]
  rw [add_mul,one_mul]
  have w : budget d (d-g) = 2^d / b + (2^b+2) := by unfold budget b;ring
  rw [w,mul_add]
  exact Nat.add_le_add b1 b2
