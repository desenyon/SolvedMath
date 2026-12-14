/- Statement targets for paper 08. Only the challenge contains proof holes.
   See SolvedMath/Coefficients.lean for the proofs, and README.md for scope. -/
import Std

namespace SolvedMath.Coefficients

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

theorem total_mono (f : Nat → Nat) {a b : Nat} (hab : a ≤ b) :
    total f a ≤ total f b := by sorry

theorem total_congr {f g : Nat → Nat} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : total f n = total g n := by sorry

theorem marked_run (f : Nat → Nat) (a r : Nat)
    (h : ∀ i, i < r → f (a+i) = 1) : total f (a+r) = total f a + r := by sorry

theorem zero_run (f : Nat → Nat) {a b : Nat} (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i < b → f i = 0) : total f b = total f a := by sorry

theorem interval_total {a b n : Nat} (hab : a ≤ b) (hbn : b ≤ n) :
    total (fun i => if a ≤ i ∧ i < b then 1 else 0) n = b-a := by sorry

theorem stopping_scale {q L : Nat} (hq : 2 ≤ q) (hL : 0 < L) :
    ∃ j : Nat, 2*L ≤ q^j ∧ q^j < 2*q*L := by sorry

def err (a : Nat → Nat) (i : Nat) : Nat := if a i = 1 then 0 else 1

theorem local_quarter (a : Nat → Nat → Nat) (W : Nat → Nat)
    {q n L : Nat} (hq : 2 ≤ q) (hL : 0 < L) (hW : L ≤ W n)
    (bound : ∀ j, 8*q*total (err (a j)) (W j) ≤ q^j)
    (stable : ∀ j, j < n → 2*L ≤ q^j →
      L ≤ W j ∧ ∀ i, i < L → a n i = a j i) :
    4*total (err (a n)) L < L := by sorry

def cover (U V L x : Nat) : Nat :=
  total (fun i => if i*L ≤ x ∧ x < i*L + U then 1 else 0) V

theorem cover_on_run {U V L R k j c : Nat}
    (hk : 0 < k) (hR : R ≤ L) (hU : U = (k-1)*L + R)
    (hj : k-1 ≤ j) (hv : j < V) (hc : c < R) : cover U V L (j*L+c) = k := by sorry

theorem many_runs (f : Nat → Nat) {s L R m : Nat} (hR : R ≤ L)
    (marked : ∀ j, s ≤ j → j < s+m → ∀ c, c < R → f (j*L+c) = 1) :
    m*R ≤ total f ((s+m)*L) := by sorry

def weight (D : Nat → Nat) (M k c : Nat) : Nat :=
  total (fun i => if c*D i = k then 1 else 0) M

theorem size_majority {U V L k R : Nat} (hk : 0 < k)
    (hV : 16*k ≤ V) (hL : 16*k ≤ L) (hR : L < R+2*k)
    (hU : U ≤ k*L) :
    U+(V-1)*L < 2*((V-(k-1))*R) := by sorry

theorem initial_majority {U V L k R : Nat} (hk : 0 < k)
    (hV : 16*k ≤ V) (hL : 16*k ≤ L) (hR : L < R+2*k)
    (hRL : R ≤ L) (hU : U = (k-1)*L+R) :
    U+(V-1)*L < 2*weight (cover U V L) (U+(V-1)*L) k 1 := by sorry

theorem disjoint_weights (D : Nat → Nat) (M : Nat) {k c : Nat} (hk : 0 < k) (hc : 2 ≤ c) :
    weight D M k c + weight D M k 1 ≤ M := by sorry

theorem merge_cell (D : Nat → Nat) {M k : Nat} (hk : 0 < k)
    (major : M < 2*weight D M k 1) (c d : Nat) :
    2*weight D M k (c+d) + M ≤
      2*(weight D M k c + weight D M k d) +
        2*M*((if c = 1 then 0 else 1) + (if d = 1 then 0 else 1)) := by sorry

theorem merge_sum (D a b : Nat → Nat) {M k : Nat} (hk : 0 < k)
    (major : M < 2*weight D M k 1) (n : Nat) :
    2*total (fun i => weight D M k (a i + b i)) n + M*n ≤
      2*total (fun i => weight D M k (a i) + weight D M k (b i)) n +
        2*M*(total (err a) n + total (err b) n) := by sorry

theorem overlap_cost (D a b : Nat → Nat) {M k n : Nat}
    (hk : 0 < k) (hM : 0 < M) (major : M < 2*weight D M k 1)
    (ha : 4*total (err a) n < n) (hb : 4*total (err b) n < n) :
    total (fun i => weight D M k (a i+b i)) n <
      total (fun i => weight D M k (a i)+weight D M k (b i)) n := by sorry

theorem prescribed_overlap {U V L k n : Nat} (hk : 0 < k) (hU : 16*k*k ≤ U)
    (hV : 16*k ≤ V) (lo : U ≤ k*L) (hi : k*L < U+2*k)
    (a b : Nat → Nat) (ha : 4*total (err a) n < n) (hb : 4*total (err b) n < n) :
    let w := weight (cover U V L) (U+(V-1)*L) k
    total (fun i => w (a i+b i)) n < total (fun i => w (a i)+w (b i)) n := by sorry

def Ordered (s : Nat → Nat) (n : Nat) : Prop :=
  ∀ i j, i ≤ j → j < n → s i ≤ s j

def window (s : Nat → Nat) (n L t : Nat) : Nat :=
  total (fun i => if s i ≤ t ∧ t < s i + L then 1 else 0) n

theorem cut_exists (s : Nat → Nat) (n t : Nat) (ord : Ordered s n) :
    ∃ b, b ≤ n ∧ ∀ i, i < n → (s i ≤ t ↔ i < b) := by sorry

theorem window_cuts (s : Nat → Nat) (n L t : Nat) (ord : Ordered s n) :
    ∃ a b, a ≤ b ∧ b ≤ n ∧ window s n L t = b-a ∧
      (∀ i, i < n → (s i + L ≤ t ↔ i < a)) ∧
      (∀ i, i < n → (s i ≤ t ↔ i < b)) := by sorry

theorem no_interior {s : Nat → Nat} {n k L a b t : Nat}
    (span : ∀ i, i+k+1 < n → s (i+k+1) ≤ s i + L)
    (ab : a ≤ b) (hk : b-a = k) (hb : b ≤ n)
    (expired : ∀ i, i < n → (s i + L ≤ t ↔ i < a))
    (active : ∀ i, i < n → (s i ≤ t ↔ i < b)) :
    a = 0 ∨ b = n := by sorry

theorem window_iff {s : Nat → Nat} {n k L : Nat}
    (ord : Ordered s n) (hk : 0 < k) (hn : k < n)
    (first : s k < s 0 + L) (last : s (n-1) < s (n-k-1) + L)
    (span : ∀ i, i+k+1 < n → s (i+k+1) ≤ s i + L) (t : Nat) :
    window s n L t = k ↔
      (s (k-1) ≤ t ∧ t < s k) ∨
      (s (n-k-1)+L ≤ t ∧ t < s (n-k)+L) := by sorry

def windowCount (s : Nat → Nat) (n L k T : Nat) : Nat :=
  total (fun t => if window s n L t = k then 1 else 0) T

theorem total_add (f g : Nat → Nat) (n : Nat) :
    total (fun t => f t + g t) n = total f n + total g n := by sorry

theorem windows_per_block {s : Nat → Nat} {n k L T : Nat}
    (ord : Ordered s n) (hk : 0 < k) (hn : k < n)
    (first : s k < s 0 + L) (last : s (n-1) < s (n-k-1) + L)
    (span : ∀ i, i+k+1 < n → s (i+k+1) ≤ s i + L)
    (cutoff : s (n-1) + L ≤ T) :
    windowCount s n L k T = (s k - s (k-1)) + (s (n-k) - s (n-k-1)) := by sorry

theorem symmetric_windows {s : Nat → Nat} {n k L T d : Nat}
    (ord : Ordered s n) (hk : 0 < k) (hn : k < n)
    (sym : ∀ i, i < n → s i + s (n-1-i) = d)
    (first : s k < s 0 + L)
    (span : ∀ i, i+k+1 < n → s (i+k+1) ≤ s i + L)
    (cutoff : s (n-1) + L ≤ T) :
    windowCount s n L k T = 2*(s k - s (k-1)) := by sorry

theorem span_of_small_blocks {s : Nat → Nat} {n N D k L g : Nat}
    (hN : k+1 ≤ N) (margin : g + 2*D ≤ L)
    (short : ∀ r i j, r*N ≤ i → i ≤ j → j < (r+1)*N → j < n →
      s j ≤ s i + D)
    (gap : ∀ i, i+1 < n → s (i+1) ≤ s i + g) :
    ∀ i, i+k+1 < n → s (i+k+1) ≤ s i + L := by sorry

theorem total_split (f : Nat → Nat) (a b : Nat) :
    total f (a+b) = total f a + total (fun i => f (a+i)) b := by sorry

theorem separated_windows {s : Nat → Nat} {a b L : Nat}
    (ord : Ordered s (a+b))
    (sep : ∀ i, i < a → s i+L ≤ s a) (t : Nat) :
    window s a L t = 0 ∨ window (fun i => s (a+i)) b L t = 0 := by sorry

theorem separated_count {s : Nat → Nat} {a b k L T : Nat}
    (ord : Ordered s (a+b)) (hk : 0 < k)
    (sep : ∀ i, i < a → s i+L ≤ s a) :
    windowCount s (a+b) L k T =
      windowCount s a L k T + windowCount (fun i => s (a+i)) b L k T := by sorry

structure Block (s : Nat → Nat) (n k L T d : Nat) : Prop where
  ord : Ordered s n
  symmetric : ∃ a, ∀ i, i < n → s i + s (n-1-i) = a
  fits : s k < s 0 + L
  span : ∀ i, i+k+1 < n → s (i+k+1) ≤ s i + L
  cutoff : s (n-1) + L ≤ T
  jump : s k - s (k-1) = d

theorem count_separated_blocks {s : Nat → Nat} {r n k L T d : Nat}
    (ord : Ordered s (r*n)) (hk : 0 < k) (hn : k < n)
    (blocks : ∀ j, j < r → Block (fun i => s (j*n+i)) n k L T d)
    (sep : ∀ j, j < r → ∀ i, i < j*n → s i+L ≤ s (j*n)) :
    windowCount s (r*n) L k T = 2*d*r := by sorry

structure Radix (q B : Nat) (s : Nat → Nat) : Prop where
  base : 2 ≤ q
  bigger : q < B
  start : s 0 = 0
  digit : ∀ i j, j < q → s (q*i+j) = B*s i + j

def diameter (q B : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => B * diameter q B n + (q-1)

def gapSize (q B : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => B * gapSize q B n - (q-1)

theorem gap_step {q B : Nat} (h : q < B) (m : Nat) :
    1 ≤ gapSize q B m ∧ gapSize q B m ≤ gapSize q B (m+1) ∧
    gapSize q B (m+1)+(q-1) = B * gapSize q B m := by sorry

theorem gap_diameter {q B : Nat} (h : q < B) (m : Nat) :
    diameter q B m + gapSize q B m = B^m := by sorry

theorem gap_formula {q B : Nat} (hq : 2 ≤ q) (h : q < B) (m : Nat) :
    (B-1)*gapSize q B m = (B-q)*B^m + (q-1) := by sorry

namespace Radix

variable {q B : Nat} {s : Nat → Nat}

theorem split (r : Radix q B s) (m a j : Nat) (hj : j < q^m) :
    s (q^m*a+j) = B^m*s a + s j := by sorry

theorem reflect (r : Radix q B s) (m i : Nat) (hi : i < q^m) :
    s i + s (q^m-1-i) = diameter q B m := by sorry

theorem adjacent (r : Radix q B s) (m i : Nat) (hi : i+1 < q^(m+1)) :
    s i < s (i+1) ∧ s (i+1) ≤ s i + gapSize q B m := by sorry

theorem strict (r : Radix q B s) (i j : Nat) (h : i < j) : s i < s j := by sorry

theorem mono (r : Radix q B s) (i j : Nat) (h : i ≤ j) : s i ≤ s j := by sorry

theorem small_block (r : Radix q B s) (m a i j : Nat)
    (lo : a*q^m ≤ i) (hi : j < (a+1)*q^m) : s j ≤ s i + diameter q B m := by sorry

theorem boundary (r : Radix q B s) (m a i : Nat) (hi : i < a*q^m) :
    s i + gapSize q B m ≤ s (a*q^m) := by sorry

theorem local_block (r : Radix q B s) {L t k m a T : Nat} (hk : 0 < k)
    (large : k < q^t) (digits : t ≤ m+1)
    (margin : gapSize q B m + 2*diameter q B t ≤ L)
    (cutoff : s (a*q^(m+1)+(q^(m+1)-1))+L ≤ T) :
    Block (fun i => s (a*q^(m+1)+i)) (q^(m+1)) k L T (s k-s (k-1)) := by sorry

theorem window_formula (r : Radix q B s) {V L t k m T : Nat}
    (hk : 0 < k) (large : k < q^t) (digits : t ≤ m+1) (enough : m+1 ≤ V)
    (margin : gapSize q B m + 2*diameter q B t ≤ L)
    (splitGap : m+1 < V → L ≤ gapSize q B (m+1))
    (cutoff : s (q^V-1)+L ≤ T) :
    windowCount s (q^V) L k T = 2*(s k-s (k-1))*q^(V-(m+1)) := by sorry

end Radix

def readDigits (q B : Nat) (hq : 2 ≤ q) : Nat → Nat
  | 0 => 0
  | n+1 => B*readDigits q B hq ((n+1)/q) + (n+1)%q
termination_by n => n
decreasing_by exact Nat.div_lt_self (by omega) hq

theorem readDigits_radix {q B : Nat} (hq : 2 ≤ q) (hB : q < B) :
    Radix q B (readDigits q B hq) := by sorry

theorem gap_mono {q B a b : Nat} (hB : q < B) (h : a ≤ b) :
    gapSize q B a ≤ gapSize q B b := by sorry

theorem finite_count {q B V L t k h : Nat} (hq : 2 ≤ q) (hB : q < B)
    (hk : 0 < k) (large : k < q^t) (digits : t ≤ min h V)
    (margin : gapSize q B (h-1) + 2*diameter q B t ≤ L)
    (splitGap : L ≤ gapSize q B h) :
    let s := readDigits q B hq
    windowCount s (q^V) L k (s (q^V-1)+L) =
      2*(s k-s (k-1))*q^(V-h) := by sorry

end SolvedMath.Coefficients
