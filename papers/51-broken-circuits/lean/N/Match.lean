module
public import N.Assemble

@[expose] public section
noncomputable section
namespace Binary
open Set
open scoped Classical

variable {d r n m k : ℕ} {B : Set (Space d)}

theorem big_square (g : ℕ) (h : 8 ≤ g) : 4*g^2 ≤ 2^g := by
  induction g,h using Nat.le_induction with
  | base => decide
  | succ g a ih =>
    rw [pow_succ 2 g]
    nlinarith

theorem room_bound (a : 2 ≤ m) (h : Range d r (8*m)) (q : d = r+r+n+r) :
    16*(2*m*d)+d ≤ 16*((2*m+1)*(n+1)) := by
  have u := h.low
  nlinarith [Nat.mul_le_mul_right r a]

theorem precise (a : 2 ≤ m) (h : Range d r (8*m)) (q : d = r+r+n+r)
    (p : (n+1)*k ≤ 2*2^d + (n+1)*(3*2^(r+r+n)+2^(r+r+r))) :
    m*d*k ≤ (2*m+1)*2^d := by
  have l := h.eight
  have v := h.low
  have w : r ≤ n := by nlinarith [Nat.mul_le_mul_right r a]
  have e := Nat.pow_le_pow_right (by decide : 0 < 2) (show r+r+r ≤ r+r+n by omega)
  have z : 16*m*(3*2^(r+r+n)+2^(r+r+r))*(n+1) ≤ 2^d := by
    have b : 64*m*(n+1) ≤ 2^r := by
      apply le_trans _ (big_square r l)
      nlinarith [h.quad,Nat.mul_le_mul_left m (show n+1 ≤ d by omega)]
    calc
      _ ≤ 16*m*(4*2^(r+r+n))*(n+1) := by gcongr;omega
      _ = 64*m*(n+1)*2^(r+r+n) := by ring
      _ ≤ 2^r*2^(r+r+n) := Nat.mul_le_mul_right _ b
      _ = _ := by rw [← pow_add,show r+(r+r+n) = d by omega]
  apply le_of_mul_le_mul_left _ (show 0 < 16*(n+1) by positivity)
  calc
    _ = 16*m*d*((n+1)*k) := by ring
    _ ≤ 16*m*d*(2*2^d + (n+1)*(3*2^(r+r+n)+2^(r+r+r))) := Nat.mul_le_mul_left _ p
    _ ≤ (16*(2*m*d)+d)*2^d := by linarith [Nat.mul_le_mul_left d z]
    _ ≤ 16*((2*m+1)*(n+1))*2^d := Nat.mul_le_mul_right _ (room_bound a h q)
    _ = _ := by ring

theorem match_upper (p : (geom (Space d)).IsBase B) (a : 2 ≤ m) (h : 2048*m^3 ≤ d) :
    ∃ k, RootedCover (geom (Space d)) B k ∧ m*d*k ≤ (2*m+1)*2^d := by
  let r := d/(8*m)
  have w : Range d r (8*m) := from_size (by omega) (by rwa [show 4*(8*m)^3 = 2048*m^3 by ring])
  have q : d = r+r+(d-3*r)+r := by
    have := w.low
    have t : 3*r ≤ d := by nlinarith [Nat.mul_le_mul_right r a]
    omega
  obtain ⟨k,e,g⟩ := construct p q
  exact ⟨k,e,precise a w q g⟩

theorem match_lower (a : 2 ≤ m) (h : 2048*m^3 ≤ d)
    (p : OrderedCover (geom (Space d)) k) :
    (2*m-1)*2^d ≤ m*d*k := by
  have w := from_size (d:=d) (m:=8*m) (by omega) (by rwa [show 4*(8*m)^3 = 2048*m^3 by ring])
  have u : (8*m+1)*(2*m-1) ≤ m*(2*(8*m-1)) := by
    zify [show 1 ≤ 2*m by omega,show 1 ≤ 8*m by omega]
    linarith
  apply le_of_mul_le_mul_left _ (show 0 < 8*m+1 by omega)
  rw [← mul_assoc]
  apply le_trans (Nat.mul_le_mul_right _ u)
  rw [mul_assoc m]
  exact (Nat.mul_le_mul_left m (necessary w p)).trans_eq (by ring)
