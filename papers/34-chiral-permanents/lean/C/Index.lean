module
public import C.Symmetry
@[expose] public section
namespace Chir
open Finset
inductive Tree where
| tip (i v : ℕ)
| fork (key : ℕ) (lo hi : Tree)

namespace Tree
def lookup : Tree → ℕ → ℕ × ℕ
| .tip i v,_ => (i,v)
| .fork key lo hi,k => if k < key then lookup lo k else lookup hi k

def good : Tree → Prop
| .tip i v => cert i = v
| .fork _ lo hi => good lo ∧ good hi

theorem exact_lookup {t : Tree} (h : good t) (k : ℕ) :
    cert (t.lookup k).1 = (t.lookup k).2 := by
  induction t with
  | tip i v => exact h
  | fork key lo hi L R =>
    rw [good] at h
    rw [lookup]
    split
    · exact L h.1
    · exact R h.2
end Tree

def canonical (k : ℕ) : ℕ :=
  let v := if k < 1024 then k else 2047-k
  min v ((v/256)*256 + (v%16)*16 + (v/16)%16)

def same (k t : ℕ) : Bool :=
  (decide (∀ j, decode k j = decode t j)) ||
  (decide (∀ j, decode k j = decode t (revUp j))) ||
  (decide (∀ j, decode k j = !(decode t j))) ||
  (decide (∀ j, decode k j = !(decode t (revUp j))))

theorem same_ok {k t : ℕ} (h : same k t = true) :
    piece (decode k) = piece (decode t) := by
  simp only [same,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with ((h|h)|h)|h
  · exact congrArg piece (funext h)
  · exact Eq.trans (congrArg piece (show decode k = decode t ∘ revUp from funext h)) (swap_piece (decode t))
  · exact Eq.trans (congrArg piece (show decode k = (fun j => !(decode t j)) from funext h)) (neg_piece (decode t))
  · exact Eq.trans (congrArg piece (show decode k = (fun j => !((decode t ∘ revUp) j)) from funext h)) (Eq.trans (neg_piece (decode t ∘ revUp)) (swap_piece (decode t)))

def signs : (r : ℕ) → Bits r → ℤ
| 0,_ => 1
| r+1,v => sgn (v 0) * signs r (fun i => v i.succ)

theorem signs_ok (r : ℕ) (v : Bits r) : signs r v = parity r v := by
  induction r with
  | zero => simp [signs,parity]
  | succ r ih => rw [signs,ih];simp only [parity,sgn,Fin.prod_univ_succ]

def fetch (t : Tree) (k : ℕ) : Bool × ℤ :=
  let z := t.lookup (canonical k)
  (same k z.1, signs 11 (decode z.1) * z.2)

theorem fetch_ok {t : Tree} (ht : t.good) (k : ℕ) (h : (fetch t k).1 = true) :
    ((fetch t k).2 : Resid) = (piece (decode k) : Resid) := by
  change same k (t.lookup (canonical k)).1 = true at h
  rw [same_ok h,cert_val,Tree.exact_lookup ht]
  simp only [fetch,signs_ok,Int.cast_mul,Int.cast_natCast]

def scan (t : Tree) : ℕ → ℕ → Bool × ℤ
| 0,k => fetch t k
| r+1,k =>
  let a := scan t r k
  let b := scan t r (k + 2^r)
  (a.1 && b.1, a.2 + b.2)

theorem scan_ok {t : Tree} (ht : t.good) (r k : ℕ) (h : (scan t r k).1 = true) :
    ((scan t r k).2 : Resid) = ↑(∑ i ∈ range (2^r), piece (decode (k+i)) : ℤ) := by
  induction r generalizing k with
  | zero => simpa [scan] using fetch_ok ht k h
  | succ r ih =>
    rw [scan] at h ⊢
    simp only [Bool.and_eq_true] at h
    simp only [Int.cast_add,ih _ h.1,ih _ h.2]
    rw [pow_succ,mul_two,sum_range_add,Int.cast_add]
    simp only [add_assoc]

end Chir
