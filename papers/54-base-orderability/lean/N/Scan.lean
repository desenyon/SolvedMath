module
public import N.Truth

@[expose] public section
namespace DM
abbrev Matrix12 := Pt → Pt → ℕ
def vertices : List Pt := [0,1,2,3,4,5,6,7,8,9,10,11]
def scan (f : Pt → ℕ) : List Pt → ℕ → Bool
  | [], t => t == 0
  | i :: l, t => (f i &&& t == f i) && scan f l (t ^^^ f i)
def edge (x : ℕ) (i j : Pt) (m : ℕ) : Bool :=
  m == 0 || (book.testBit (2^j.val + x - 2^i.val) &&
    (m &&& ((book <<< 2^j.val) >>> 2^i.val) == m))
def check (x : ℕ) (w : Matrix12) : Bool :=
  vertices.all fun i =>
    (hot i).testBit x == x.testBit i.val &&
    scan (w i) vertices (if x.testBit i.val then (book ^^^ hot i) &&& (2^x-1) else 0) &&
    scan (fun j => w j i) vertices (if x.testBit i.val then 0 else hot i &&& (2^x-1)) &&
    (vertices.all fun j => edge x i j (w i j))

abbrev Batch := List (ℕ × Matrix12)
def checked : Batch → ℕ
  | [] => 0
  | (x,w)::l => (if check x w then 2^x else 0) ||| checked l

theorem certifies {l : Batch} {x : ℕ} (h : (checked l).testBit x = true) :
    ∃ w, check x w = true := by
  induction l with
  | nil => simp [checked] at h
  | cons p l ih =>
    rcases p with ⟨i,w⟩
    rw [checked,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · split at h
      next g =>
        rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
        exact ⟨w,h ▸ g⟩
      simp at h
    exact ih h
