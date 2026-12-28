module
public import N.Parts
public import N.Last
public import N.Scale
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section
noncomputable section
namespace Gap
open Set Module
open scoped Classical

variable {p d h m : ℕ} {K : Type} [Field K] [Fintype K]

theorem force (r : ∃ c t : ℕ, ExpChar K c ∧ p = c^t) (q : Fintype.card K = p^h) (v : 0 < p) (l : d+1 ≤ p) :
    (p^d)^h ≤ (p^d-1)^h + bcdec (plane K d) :=
  obstruction r q v l (attained (fun x _ y _ => simple x y) (rank_whole K d))

theorem near (r : ∃ c t : ℕ, ExpChar K c ∧ p = c^t) (q : Fintype.card K = p^h) (w : d*(d+1) < p)
    (l : 1 ≤ d) (f : 1 ≤ m) (a : d*m*(2*d+1)*p^d ≤ h) :
    (p^d)^h ≤ (p^d-1)^h + bcdec (plane K d) ∧
    (d*m-1)*max (density (plane K d)) (dec (plane K d)+1) ≤ m * bcdec (plane K d) := by
  have z : d+1 ≤ p := by nlinarith
  have v : 0 < p := by omega
  have b := force r q v z
  have H : 1 ≤ h := lt_of_lt_of_le (by positivity : 0 < d*m*(2*d+1)*p^d) a
  have u : p ≤ p^h := by simpa using Nat.pow_le_pow_right v H
  have t := economical (K:=K) l (by omega)
  rw [size,q,← pow_mul,mul_comm h d,pow_mul] at t
  have y : 2 ≤ p^d := by
    have : p ≤ p^d := by simpa using Nat.pow_le_pow_right v l
    omega
  exact ⟨b,compare l f t b (discount y a)⟩

theorem example_family {c : ℕ} (g : c.Prime) (l : 1 ≤ d) (f : 1 ≤ m) :
    ∃ p : ℕ, (∃ t : ℕ, p = c^t) ∧ d*(d+1) < p ∧
    ∀ h : ℕ, d*m*(2*d+1)*p^d ≤ h →
      ∃ (L : Type) (_ : Field L) (_ : Fintype L), CharP L c ∧ Fintype.card L = p^h ∧
      ∃ M : Matroid (Vec L d), M.E = univ ∧ (∀ S, M.Indep S ↔ LinearIndepOn L pt S) ∧
        PairwiseIndependent M ∧ M.eRank.toNat = d+1 ∧ M.E.ncard = (p^d)^h ∧
        (p^d)^h ≤ (p^d-1)^h + bcdec M ∧
        (d*m-1)*max (density M) (dec M+1) ≤ m * bcdec M := by
  let t := d*(d+1)
  let p := c^t
  have w : d*(d+1) < p := (Nat.lt_two_pow_self (n:=t)).trans_le (Nat.pow_le_pow_left g.two_le t)
  refine ⟨p,⟨t,rfl⟩,w,fun h a => ?_⟩
  let : Fact c.Prime := ⟨g⟩
  let L := GaloisField c (t*h)
  let : Fintype L := Fintype.ofFinite L
  have v : 0 < p := by omega
  have j : 0 < h := lt_of_lt_of_le (by positivity : 0 < d*m*(2*d+1)*p^d) a
  have o : 0 < t := by unfold t;positivity
  have q : Fintype.card L = p^h := by
    rw [← Nat.card_eq_fintype_card]
    exact (GaloisField.card c (t*h) (Nat.mul_pos o j).ne').trans (pow_mul c t h)
  have r : ∃ a b : ℕ, ExpChar L a ∧ p = a^b := ⟨c,t,inferInstance,rfl⟩
  refine ⟨L,inferInstance,inferInstance,inferInstance,q,plane L d,rfl,fun _ => linear_iff,
    fun x _ y _ => simple x y,rank_whole L d,?_,near r q w l f a⟩
  rw [population,q,← pow_mul,mul_comm h d,pow_mul]
