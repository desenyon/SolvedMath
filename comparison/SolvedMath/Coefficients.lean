import Std

/-!
# Finite arguments for Stanley's coefficient problem (paper 08)

This file verifies local estimates used in the paper.  It works with natural
number coefficient arrays, sums on finite half-open intervals and counts of
integer windows.  The coefficients for the two initial geometric blocks are
defined by counting their covering intervals.

It does not build a theory of formal series, prove the analytic sign or
unit-equation arguments, or prove the rationality or natural-boundary
statements.  The hypotheses of the results identify the needed inputs.
-/

namespace SolvedMath.Coefficients

/-- Sum over indices 0 to n-1. -/
def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

theorem total_mono (f : Nat → Nat) {a b : Nat} (hab : a ≤ b) :
    total f a ≤ total f b := by
  induction b with
  | zero => have : a = 0 := by omega
            subst a
            exact Nat.le_refl _
  | succ b ih =>
    by_cases h : a = b + 1
    · subst a
      exact Nat.le_refl _
    · rw [total]
      exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem total_congr {f g : Nat → Nat} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : total f n = total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, h n (by omega), ih (fun i hi => h i (by omega))]

/-- An interval of marked positions contributes its entire length. -/
theorem marked_run (f : Nat → Nat) (a r : Nat)
    (h : ∀ i, i < r → f (a+i) = 1) : total f (a+r) = total f a + r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [← Nat.add_assoc, total, h r (by omega), ih (fun i hi => h i (by omega))]
    omega

theorem zero_run (f : Nat → Nat) {a b : Nat} (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i < b → f i = 0) : total f b = total f a := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a
    rfl
  | succ b ih =>
    by_cases eq : a = b+1
    · rw [eq]
    · rw [total, h b (by omega) (by omega),
          ih (by omega) (fun i u v => h i u (by omega)), Nat.add_zero]

theorem interval_total {a b n : Nat} (hab : a ≤ b) (hbn : b ≤ n) :
    total (fun i => if a ≤ i ∧ i < b then 1 else 0) n = b-a := by
  let f := fun i : Nat => if a ≤ i ∧ i < b then 1 else 0
  have start := zero_run f (Nat.zero_le a) (by
    intro i _ hi; simp [f, Nat.not_le.mpr hi])
  have mid := marked_run f a (b-a) (by
    intro i hi; simp [f, show a+i < b by omega])
  have finish := zero_run f hbn (by
    intro i hi _; simp [f, Nat.not_lt.mpr hi])
  rw [Nat.add_sub_of_le hab, start, total, Nat.zero_add] at mid
  exact finish.trans mid

/-! ## Section 2.1, the local error bound in Lemma 2 -/

/-- A stopping scale comparable to twice the interval length. -/
theorem stopping_scale {q L : Nat} (hq : 2 ≤ q) (hL : 0 < L) :
    ∃ j : Nat, 2*L ≤ q^j ∧ q^j < 2*q*L := by
  have aux : ∀ n : Nat, 2*L ≤ q^n → ∃ j : Nat, 2*L ≤ q^j ∧ q^j < 2*q*L := by
    intro n
    induction n with
    | zero => simp; omega
    | succ n ih =>
      intro hn
      by_cases h : 2*L ≤ q^n
      · exact ih h
      · refine ⟨n+1, hn, ?_⟩
        rw [Nat.pow_succ, Nat.mul_right_comm 2 q L]
        exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  exact aux (2*L) (Nat.le_of_lt (Nat.lt_pow_self hq))

def err (a : Nat → Nat) (i : Nat) : Nat := if a i = 1 then 0 else 1

/-- The global bound 8 q E_j ≤ q^j and stabilization of each first
    L terms by scale 2L imply the strict local quarter bound.
    Reflection applies the same proof to the other end. -/
theorem local_quarter (a : Nat → Nat → Nat) (W : Nat → Nat)
    {q n L : Nat} (hq : 2 ≤ q) (hL : 0 < L) (hW : L ≤ W n)
    (bound : ∀ j, 8*q*total (err (a j)) (W j) ≤ q^j)
    (stable : ∀ j, j < n → 2*L ≤ q^j →
      L ≤ W j ∧ ∀ i, i < L → a n i = a j i) :
    4*total (err (a n)) L < L := by
  obtain ⟨j, lo, hi⟩ := stopping_scale hq hL
  have localBound : 8*q*total (err (a n)) L ≤ q^j := by
    by_cases h : n ≤ j
    · exact Nat.le_trans (Nat.mul_le_mul_left _ (total_mono _ hW))
        (Nat.le_trans (bound n) (Nat.pow_le_pow_right (by omega) h))
    · obtain ⟨wide, same⟩ := stable j (by omega) lo
      have e : total (err (a n)) L = total (err (a j)) L :=
        total_congr (by intro i hi'; simp [err, same i hi'])
      rw [e]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (total_mono _ wide)) (bound j)
  have strict := Nat.lt_of_le_of_lt localBound hi
  rw [Nat.mul_right_comm 8, Nat.mul_right_comm 2] at strict
  have := Nat.lt_of_mul_lt_mul_right strict
  omega

/-! ## Section 3, Lemma 4. Intervals of the two-block prefix -/

/-- Coefficient of degree x in
    (1+...+X^(U−1))(1+X^L+...+X^((V−1)L)). -/
def cover (U V L x : Nat) : Nat :=
  total (fun i => if i*L ≤ x ∧ x < i*L + U then 1 else 0) V

theorem cover_on_run {U V L R k j c : Nat}
    (hk : 0 < k) (hR : R ≤ L) (hU : U = (k-1)*L + R)
    (hj : k-1 ≤ j) (hv : j < V) (hc : c < R) : cover U V L (j*L+c) = k := by
  have eq : cover U V L (j*L+c) =
      total (fun i => if j+1-k ≤ i ∧ i < j+1 then 1 else 0) V := by
    unfold cover
    apply total_congr
    intro i _
    have first : i*L ≤ j*L+c ↔ i < j+1 := by
      constructor
      · intro h
        apply Decidable.byContradiction; intro h'
        have := Nat.mul_le_mul_right L (show j+1 ≤ i by omega)
        rw [Nat.succ_mul] at this
        omega
      · intro h
        have := Nat.mul_le_mul_right L (show i ≤ j by omega)
        omega
    have second : j*L+c < i*L+U ↔ j+1-k ≤ i := by
      constructor
      · intro h
        apply Decidable.byContradiction; intro h'
        have hm := Nat.mul_le_mul_right L (show i+(k-1)+1 ≤ j by omega)
        rw [Nat.succ_mul, Nat.add_mul] at hm
        omega
      · intro h
        have hm := Nat.mul_le_mul_right L (show j ≤ i+(k-1) by omega)
        rw [Nat.add_mul] at hm
        omega
    simp only [first, second, and_comm]
  rw [eq, interval_total (by omega) (by omega)]
  omega

theorem many_runs (f : Nat → Nat) {s L R m : Nat} (hR : R ≤ L)
    (marked : ∀ j, s ≤ j → j < s+m → ∀ c, c < R → f (j*L+c) = 1) :
    m*R ≤ total f ((s+m)*L) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have earlier := ih (fun j jlo jhi => marked j jlo (by omega))
    have row := marked_run f ((s+m)*L) R (marked (s+m) (by omega) (by omega))
    have larger := total_mono f (show (s+m)*L+R ≤ (s+(m+1))*L by
      rw [← Nat.add_assoc, Nat.succ_mul]; omega)
    rw [Nat.succ_mul]
    omega

/-- Number of coefficients equal to k in the scaled coefficient array cD. -/
def weight (D : Nat → Nat) (M k c : Nat) : Nat :=
  total (fun i => if c*D i = k then 1 else 0) M

/-- The size estimate used in Lemma 4. The parameter R is the width of
    the run in each row. All divisions have been cleared. -/
theorem size_majority {U V L k R : Nat} (hk : 0 < k)
    (hV : 16*k ≤ V) (hL : 16*k ≤ L) (hR : L < R+2*k)
    (hU : U ≤ k*L) :
    U+(V-1)*L < 2*((V-(k-1))*R) := by
  have h1 := Nat.mul_le_mul
    (show 15*V ≤ 16*(V-(k-1)) by omega) (show 7*L ≤ 8*R by omega)
  rw [Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm 16] at h1
  have h2 := Nat.mul_le_mul_right L hV
  rw [Nat.mul_assoc] at h2
  have h3 := Nat.mul_le_mul_right L (Nat.sub_le V 1)
  have pos := Nat.mul_pos (show V > 0 by omega) (show L > 0 by omega)
  omega

/-- Actual strict-majority conclusion for the coefficient array.
    The hypothesis on U, together with the bounds on R, expresses the
    paper's choice of L rounded up, with one optional further increment. -/
theorem initial_majority {U V L k R : Nat} (hk : 0 < k)
    (hV : 16*k ≤ V) (hL : 16*k ≤ L) (hR : L < R+2*k)
    (hRL : R ≤ L) (hU : U = (k-1)*L+R) :
    U+(V-1)*L < 2*weight (cover U V L) (U+(V-1)*L) k 1 := by
  let f := fun i => if 1*cover U V L i = k then 1 else 0
  have low := many_runs f (s:=k-1) (m:=V-k) hRL (by
    intro j hj hjv c hc
    have he := cover_on_run hk hRL hU hj (show j < V by omega) hc
    simp [f, he])
  rw [show k-1+(V-k) = V-1 by omega] at low
  -- The final row can be truncated when k=1. Only its first R cells matter.
  have finalRow := marked_run f ((V-1)*L) R (by
    intro c hc
    have he := cover_on_run hk hRL hU (show k-1 ≤ V-1 by omega) (show V-1 < V by omega) hc
    simp [f, he])
  have last := total_mono f (show (V-1)*L+R ≤ U+(V-1)*L by omega)
  have e1 : k*L = (k-1)*L+L := by
    rw [← Nat.succ_mul, show (k-1).succ = k by omega]
  have many : (V-(k-1))*R ≤ total f (U+(V-1)*L) := by
    rw [show V-(k-1) = (V-k).succ by omega, Nat.succ_mul]
    omega
  exact Nat.lt_of_lt_of_le (size_majority hk hV hL hR (by omega : U ≤ k*L))
    (Nat.mul_le_mul_left 2 many)

/-! ## Section 3, the strict cost of an overlap -/

/-- For c ≥ 2 the positions contributing a k in D and cD are disjoint. -/
theorem disjoint_weights (D : Nat → Nat) (M : Nat) {k c : Nat} (hk : 0 < k) (hc : 2 ≤ c) :
    weight D M k c + weight D M k 1 ≤ M := by
  unfold weight
  induction M with
  | zero => simp [total]
  | succ M ih =>
    simp only [total, Nat.one_mul] at ih ⊢
    by_cases h : D M = k
    · have hne : c*D M ≠ k := by
        have := Nat.mul_le_mul_right (D M) hc
        omega
      rw [if_pos h, if_neg hne]
      omega
    · rw [if_neg h]
      split <;> omega

/-- Saved count before a merge, in units scaled by two.
    A good pair saves at least M and any pair loses at most M. -/
theorem merge_cell (D : Nat → Nat) {M k : Nat} (hk : 0 < k)
    (major : M < 2*weight D M k 1) (c d : Nat) :
    2*weight D M k (c+d) + M ≤
      2*(weight D M k c + weight D M k d) +
        2*M*((if c = 1 then 0 else 1) + (if d = 1 then 0 else 1)) := by
  by_cases hx : c = 0
  · subst c
    simp
    split <;> omega
  by_cases hy : d = 0
  · subst d
    simp
    split <;> omega
  have bound := disjoint_weights D M hk (show 2 ≤ c+d by omega)
  by_cases h1 : c = 1 <;> by_cases h2 : d = 1
  · subst c; subst d
    simp at bound ⊢
    omega
  · simp [h1,h2] at *
    omega
  · simp [h1,h2] at *
    omega
  · simp [h1,h2] at *
    omega

theorem merge_sum (D a b : Nat → Nat) {M k : Nat} (hk : 0 < k)
    (major : M < 2*weight D M k 1) (n : Nat) :
    2*total (fun i => weight D M k (a i + b i)) n + M*n ≤
      2*total (fun i => weight D M k (a i) + weight D M k (b i)) n +
        2*M*(total (err a) n + total (err b) n) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have cell := merge_cell D hk major (a n) (b n)
    simp only [total, Nat.mul_succ]
    rw [show total (err a) n + err a n + (total (err b) n + err b n)
       = (total (err a) n + total (err b) n) + (err a n + err b n) by omega,
       Nat.mul_add (2*M)]
    unfold err
    unfold err at ih
    omega

theorem overlap_cost (D a b : Nat → Nat) {M k n : Nat}
    (hk : 0 < k) (hM : 0 < M) (major : M < 2*weight D M k 1)
    (ha : 4*total (err a) n < n) (hb : 4*total (err b) n < n) :
    total (fun i => weight D M k (a i+b i)) n <
      total (fun i => weight D M k (a i)+weight D M k (b i)) n := by
  have hs := merge_sum D a b hk major n
  have cost := Nat.mul_lt_mul_of_pos_left
    (show 2*(total (err a) n+total (err b) n) < n by omega) hM
  rw [← Nat.mul_assoc, Nat.mul_comm M 2] at cost
  omega

/-- Combined form of the initial density and overlap argument. The two
    inequalities on k*L allow either of the paper's rounded lengths.
    The arrays a and b are the two coefficient strings being merged.
    Their lengths n must be positive by the strict quarter bounds. -/
theorem prescribed_overlap {U V L k n : Nat} (hk : 0 < k) (hU : 16*k*k ≤ U)
    (hV : 16*k ≤ V) (lo : U ≤ k*L) (hi : k*L < U+2*k)
    (a b : Nat → Nat) (ha : 4*total (err a) n < n) (hb : 4*total (err b) n < n) :
    let w := weight (cover U V L) (U+(V-1)*L) k
    total (fun i => w (a i+b i)) n < total (fun i => w (a i)+w (b i)) n := by
  have hL : 16*k ≤ L := by
    apply Nat.le_of_mul_le_mul_right (c:=k) _ hk
    rw [Nat.mul_comm L]
    omega
  have ek : k*L = (k-1)*L+L := by
    rw [← Nat.succ_mul, show (k-1).succ = k by omega]
  let R := U-(k-1)*L
  have hr : L < R+2*k := by unfold R; omega
  have hr' : R ≤ L := by unfold R; omega
  have hu : U = (k-1)*L+R := by unfold R; omega
  have major := initial_majority hk hV hL hr hr' hu
  have pos := Nat.mul_pos (show 16*k > 0 by omega) hk
  exact overlap_cost (cover U V L) a b hk (by omega) major ha hb

/-! ## Section 4.1, windows in an ordered set of points -/

/-- Weak monotonicity suffices for the counting argument. -/
def Ordered (s : Nat → Nat) (n : Nat) : Prop :=
  ∀ i j, i ≤ j → j < n → s i ≤ s j

/-- A window with right endpoint t counts the points s(i) with
    s(i) ≤ t < s(i) + L. This convention works also at t < L. -/
def window (s : Nat → Nat) (n L t : Nat) : Nat :=
  total (fun i => if s i ≤ t ∧ t < s i + L then 1 else 0) n

/-- The point cut is the number of entries at most t. -/
theorem cut_exists (s : Nat → Nat) (n t : Nat) (ord : Ordered s n) :
    ∃ b, b ≤ n ∧ ∀ i, i < n → (s i ≤ t ↔ i < b) := by
  induction n with
  | zero => exact ⟨0, Nat.le_refl 0, by intro i hi; omega⟩
  | succ n ih =>
    by_cases h : s n ≤ t
    · refine ⟨n+1, Nat.le_refl _, ?_⟩
      intro i hi
      exact ⟨fun _ => hi, fun _ => Nat.le_trans (ord i n (by omega) (by omega)) h⟩
    · obtain ⟨b, hb, cut⟩ := ih (fun i j le hj => ord i j le (by omega))
      refine ⟨b, by omega, ?_⟩
      intro i hi
      by_cases low : i < n
      · exact cut i low
      · have : i = n := by omega
        subst i
        omega

/-- There are two cuts. Points before the first have expired, and
    the points between the cuts are exactly those in the window. -/
theorem window_cuts (s : Nat → Nat) (n L t : Nat) (ord : Ordered s n) :
    ∃ a b, a ≤ b ∧ b ≤ n ∧ window s n L t = b-a ∧
      (∀ i, i < n → (s i + L ≤ t ↔ i < a)) ∧
      (∀ i, i < n → (s i ≤ t ↔ i < b)) := by
  obtain ⟨a, ha, expired⟩ := cut_exists (fun i => s i + L) n t (by
    intro i j ij hj; exact Nat.add_le_add_right (ord i j ij hj) L)
  obtain ⟨b, hb, active⟩ := cut_exists s n t ord
  have ab : a ≤ b := by
    by_cases h : b < a
    · have e : s b + L ≤ t := (expired b (by omega)).mpr h
      have := (active b (by omega)).mp (by omega)
      omega
    · omega
  refine ⟨a, b, ab, hb, ?_, expired, active⟩
  have same : window s n L t = total (fun i => if a ≤ i ∧ i < b then 1 else 0) n := by
    apply total_congr
    intro i hi
    have p : s i + L ≤ t ↔ i < a := expired i hi
    have r := active i hi
    split <;> split <;> omega
  exact same.trans (interval_total ab hb)

/-- The first or last point must be included in every k-point window,
    provided every k+1 consecutive gaps have total length at most L. -/
theorem no_interior {s : Nat → Nat} {n k L a b t : Nat}
    (span : ∀ i, i+k+1 < n → s (i+k+1) ≤ s i + L)
    (ab : a ≤ b) (hk : b-a = k) (hb : b ≤ n)
    (expired : ∀ i, i < n → (s i + L ≤ t ↔ i < a))
    (active : ∀ i, i < n → (s i ≤ t ↔ i < b)) :
    a = 0 ∨ b = n := by
  by_cases h : a = 0
  · exact Or.inl h
  by_cases h' : b = n
  · exact Or.inr h'
  have l := (expired (a-1) (by omega)).mpr (by omega)
  have r := active b (by omega)
  have u := span (a-1) (by omega)
  rw [show a-1+k+1 = b by omega] at u
  omega

/-- Exact endpoint characterization for every right endpoint t.
    The first k+1 points fit in the initial window and the final
    k+1 points fit in the terminal window. -/
theorem window_iff {s : Nat → Nat} {n k L : Nat}
    (ord : Ordered s n) (hk : 0 < k) (hn : k < n)
    (first : s k < s 0 + L) (last : s (n-1) < s (n-k-1) + L)
    (span : ∀ i, i+k+1 < n → s (i+k+1) ≤ s i + L) (t : Nat) :
    window s n L t = k ↔
      (s (k-1) ≤ t ∧ t < s k) ∨
      (s (n-k-1)+L ≤ t ∧ t < s (n-k)+L) := by
  obtain ⟨a,b,ab,bn,w,exp,act⟩ := window_cuts s n L t ord
  have e0 := exp 0 (by omega)
  have en := exp (n-k-1) (by omega)
  have en' := exp (n-k) (by omega)
  have ak := act (k-1) (by omega)
  have ak' := act k hn
  have an := act (n-1) (by omega)
  constructor
  · intro h
    have alt := no_interior span ab (show b-a = k by omega) bn exp act
    omega
  · intro h
    omega

/-- Count all right endpoints of k-point windows below the cutoff T. -/
def windowCount (s : Nat → Nat) (n L k T : Nat) : Nat :=
  total (fun t => if window s n L t = k then 1 else 0) T

theorem total_add (f g : Nat → Nat) (n : Nat) :
    total (fun t => f t + g t) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total, ih]
    omega

/-- The theorem counts all windows in a single translate. T may exceed
    the support, so multiple blocks can use the same cutoff. -/
theorem windows_per_block {s : Nat → Nat} {n k L T : Nat}
    (ord : Ordered s n) (hk : 0 < k) (hn : k < n)
    (first : s k < s 0 + L) (last : s (n-1) < s (n-k-1) + L)
    (span : ∀ i, i+k+1 < n → s (i+k+1) ≤ s i + L)
    (cutoff : s (n-1) + L ≤ T) :
    windowCount s n L k T = (s k - s (k-1)) + (s (n-k) - s (n-k-1)) := by
  let f := fun t : Nat => if s (k-1) ≤ t ∧ t < s k then 1 else 0
  let g := fun t : Nat => if s (n-k-1)+L ≤ t ∧ t < s (n-k)+L then 1 else 0
  have left := ord (k-1) k (by omega) hn
  have right := ord (n-k-1) (n-k) (by omega) (by omega)
  have separated := ord 0 (n-k-1) (by omega) (by omega)
  have top := ord (n-k) (n-1) (by omega) (by omega)
  have eq : windowCount s n L k T = total (fun t => f t + g t) T := by
    apply total_congr
    intro t _
    have characterization := window_iff ord hk hn first last span t
    simp only [f,g]
    split <;> split <;> split <;> omega
  have leq : total f T = s k - s (k-1) := interval_total left (by omega)
  have req : total g T = s (n-k)+L - (s (n-k-1)+L) :=
    interval_total (by omega) (by omega)
  rw [eq, total_add, leq, req]
  omega

theorem symmetric_windows {s : Nat → Nat} {n k L T d : Nat}
    (ord : Ordered s n) (hk : 0 < k) (hn : k < n)
    (sym : ∀ i, i < n → s i + s (n-1-i) = d)
    (first : s k < s 0 + L)
    (span : ∀ i, i+k+1 < n → s (i+k+1) ≤ s i + L)
    (cutoff : s (n-1) + L ≤ T) :
    windowCount s n L k T = 2*(s k - s (k-1)) := by
  have e0 := sym 0 (by omega)
  have ek := sym k hn
  have ek' := sym (k-1) (by omega)
  rw [Nat.sub_zero] at e0
  rw [show n-1-k = n-k-1 by omega] at ek
  rw [show n-1-(k-1) = n-k by omega] at ek'
  have last : s (n-1) < s (n-k-1)+L := by omega
  rw [windows_per_block ord hk hn first last span cutoff]
  omega

/-- Each block of N points has diameter at most D. A run of k+1
    gaps can cross at most one boundary, because N ≥ k+1. -/
theorem span_of_small_blocks {s : Nat → Nat} {n N D k L g : Nat}
    (hN : k+1 ≤ N) (margin : g + 2*D ≤ L)
    (short : ∀ r i j, r*N ≤ i → i ≤ j → j < (r+1)*N → j < n →
      s j ≤ s i + D)
    (gap : ∀ i, i+1 < n → s (i+1) ≤ s i + g) :
    ∀ i, i+k+1 < n → s (i+k+1) ≤ s i + L := by
  intro i hi
  let r := i/N
  have start : r*N ≤ i := Nat.div_mul_le_self i N
  have stop : i < (r+1)*N := by
    have h := Nat.div_add_mod i N
    have m := Nat.mod_lt i (show N > 0 by omega)
    rw [Nat.mul_comm] at h
    rw [Nat.succ_mul]
    unfold r
    omega
  by_cases h : i+k+1 < (r+1)*N
  · have := short r i (i+k+1) start (by omega) h hi
    omega
  · let b := (r+1)*N
    have hb : b ≤ i+k+1 := by unfold b; omega
    have ib : i < b := stop
    have before := short r i (b-1) start (by omega)
      (show b-1 < b by omega) (by omega)
    have after := short (r+1) b (i+k+1) (Nat.le_refl _) hb
      (by rw [Nat.succ_mul]; change i+k+1 < b+N; omega) hi
    have across := gap (b-1) (by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ b by omega)] at across
    omega

/-! ### Combining separated translates -/

theorem total_split (f : Nat → Nat) (a b : Nat) :
    total f (a+b) = total f a + total (fun i => f (a+i)) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc, total, ih]
    simp only [total, Nat.add_assoc]

/-- A window cannot see both sides of a separating gap, even for gap L. -/
theorem separated_windows {s : Nat → Nat} {a b L : Nat}
    (ord : Ordered s (a+b))
    (sep : ∀ i, i < a → s i+L ≤ s a) (t : Nat) :
    window s a L t = 0 ∨ window (fun i => s (a+i)) b L t = 0 := by
  by_cases h : s a ≤ t
  · left
    exact zero_run _ (Nat.zero_le a) (by
      intro i _ hi
      have ne := Nat.not_lt.mpr (Nat.le_trans (sep i hi) h)
      simp [ne])
  · right
    exact zero_run _ (Nat.zero_le b) (by
      intro i _ hi
      have cmp := ord a (a+i) (by omega) (by omega)
      simp [show ¬s (a+i) ≤ t by omega])

theorem separated_count {s : Nat → Nat} {a b k L T : Nat}
    (ord : Ordered s (a+b)) (hk : 0 < k)
    (sep : ∀ i, i < a → s i+L ≤ s a) :
    windowCount s (a+b) L k T =
      windowCount s a L k T + windowCount (fun i => s (a+i)) b L k T := by
  unfold windowCount
  rw [← total_add]
  apply total_congr
  intro t _
  have splitW : window s (a+b) L t =
      window s a L t + window (fun i => s (a+i)) b L t :=
    total_split (fun i => if s i ≤ t ∧ t < s i + L then 1 else 0) a b
  have h := separated_windows ord sep t
  split <;> split <;> split <;> omega

/-- Local hypotheses on a translate of n points. d specifies the gap
    between entries k-1 and k, numbered from zero. -/
structure Block (s : Nat → Nat) (n k L T d : Nat) : Prop where
  ord : Ordered s n
  symmetric : ∃ a, ∀ i, i < n → s i + s (n-1-i) = a
  fits : s k < s 0 + L
  span : ∀ i, i+k+1 < n → s (i+k+1) ≤ s i + L
  cutoff : s (n-1) + L ≤ T
  jump : s k - s (k-1) = d

/-- The factor two and the multiplicity of blocks in equation (5).
    In the paper, n = q^m, r = q^(V-m) and d = δ_k. -/
theorem count_separated_blocks {s : Nat → Nat} {r n k L T d : Nat}
    (ord : Ordered s (r*n)) (hk : 0 < k) (hn : k < n)
    (blocks : ∀ j, j < r → Block (fun i => s (j*n+i)) n k L T d)
    (sep : ∀ j, j < r → ∀ i, i < j*n → s i+L ≤ s (j*n)) :
    windowCount s (r*n) L k T = 2*d*r := by
  induction r with
  | zero =>
    rw [Nat.zero_mul, Nat.mul_zero]
    exact zero_run _ (Nat.zero_le T) (by
      intro i _ _
      simp [window, total, show 0 ≠ k by omega])
  | succ r ih =>
    rw [Nat.succ_mul] at ord ⊢
    have prev := ih (fun i j ij hj => ord i j ij (by omega))
      (fun j hj => blocks j (by omega)) (fun j hj => sep j (by omega))
    have curr := blocks r (by omega)
    obtain ⟨a, sym⟩ := curr.symmetric
    have one := symmetric_windows curr.ord hk hn sym curr.fits curr.span curr.cutoff
    rw [curr.jump] at one
    rw [separated_count ord hk (sep r (by omega)), prev, one, Nat.mul_succ]

/-! ## Digit geometry in Section 4.1

"Radix" spells out the place-value rule. It characterizes s globally,
rather than taking a family of block and gap hypotheses as input.
-/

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
    gapSize q B (m+1)+(q-1) = B * gapSize q B m := by
  have aux : ∀ n, 1 ≤ gapSize q B n →
      gapSize q B n + (q-1) ≤ B * gapSize q B n := by
    intro n hn
    have he := Nat.mul_le_mul_right (gapSize q B n) (show q+1 ≤ B by omega)
    have hf := Nat.mul_le_mul_left q hn
    rw [Nat.succ_mul] at he
    rw [Nat.mul_one] at hf
    omega
  have pos : 1 ≤ gapSize q B m := by
    induction m with
    | zero => exact Nat.le_refl _
    | succ m ih =>
      have hx := aux m ih
      rw [gapSize]; omega
  have hx := aux m pos
  rw [gapSize]
  omega

theorem gap_diameter {q B : Nat} (h : q < B) (m : Nat) :
    diameter q B m + gapSize q B m = B^m := by
  induction m with
  | zero => simp [diameter, gapSize]
  | succ m ih =>
    have he := (gap_step h m).2.2
    rw [diameter, Nat.pow_succ', ← ih, Nat.mul_add]
    omega

/-- Equation (7), with its denominator B−1 cleared. -/
theorem gap_formula {q B : Nat} (hq : 2 ≤ q) (h : q < B) (m : Nat) :
    (B-1)*gapSize q B m = (B-q)*B^m + (q-1) := by
  induction m with
  | zero => simp [gapSize]; omega
  | succ m ih =>
    have he := congrArg (fun x => (B-1)*x) (gap_step h m).2.2
    simp only [Nat.mul_add] at he
    rw [Nat.mul_left_comm (B-1) B, ih, Nat.mul_add B] at he
    rw [Nat.sub_mul B 1 (q-1), Nat.one_mul] at he
    rw [Nat.pow_succ', Nat.mul_left_comm (B-q) B]
    have cmp := Nat.mul_le_mul_right (q-1) (show 1 ≤ B by omega)
    rw [Nat.one_mul] at cmp
    omega

namespace Radix
variable {q B : Nat} {s : Nat → Nat}

theorem split (r : Radix q B s) (m a j : Nat) (hj : j < q^m) :
    s (q^m*a+j) = B^m*s a + s j := by
  have hq := r.base
  induction m generalizing j with
  | zero =>
    rw [Nat.pow_zero] at hj
    simp [show j=0 by omega, r.start]
  | succ m ih =>
    have hm := Nat.mod_lt j (show 0 < q by omega)
    have hd := Nat.div_add_mod j q
    have hl : j/q < q^m := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
      rw [Nat.pow_succ] at hj; exact hj)
    have eq : q^(m+1)*a+j = q*(q^m*a+j/q)+j%q := by
      rw [Nat.pow_succ', Nat.mul_assoc, Nat.mul_add]; omega
    have sj := r.digit (j/q) (j%q) hm
    rw [hd] at sj
    rw [eq, r.digit _ _ hm, ih _ hl, sj, Nat.pow_succ', Nat.mul_add, Nat.mul_assoc,
        Nat.add_assoc]

theorem reflect (r : Radix q B s) (m i : Nat) (hi : i < q^m) :
    s i + s (q^m-1-i) = diameter q B m := by
  have hq := r.base
  induction m generalizing i with
  | zero =>
    rw [Nat.pow_zero] at hi
    simp [show i=0 by omega, r.start, diameter]
  | succ m ih =>
    have hm := Nat.mod_lt i (show 0 < q by omega)
    have hd := Nat.div_add_mod i q
    have hl : i/q < q^m := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
      rw [Nat.pow_succ] at hi; exact hi)
    have eq : q^(m+1)-1-i = q*(q^m-1-i/q)+(q-1-i%q) := by
      have hle := Nat.mul_le_mul_left q (show i/q+1 ≤ q^m by omega)
      rw [Nat.mul_succ] at hle
      rw [Nat.pow_succ', Nat.mul_sub, Nat.mul_sub, Nat.mul_one]
      omega
    have si := r.digit (i/q) (i%q) hm
    rw [hd] at si
    rw [eq, r.digit _ _ (by omega), si, diameter, ← ih _ hl, Nat.mul_add]
    omega

/-- Every gap between points obtained with m+1 digits is at most g_m. -/
theorem adjacent (r : Radix q B s) (m i : Nat) (hi : i+1 < q^(m+1)) :
    s i < s (i+1) ∧ s (i+1) ≤ s i + gapSize q B m := by
  have hq := r.base
  have hB := r.bigger
  induction m generalizing i with
  | zero =>
    rw [Nat.pow_one] at hi
    have h1 := r.digit 0 i (by omega)
    have h2 := r.digit 0 (i+1) hi
    simp only [Nat.mul_zero, Nat.zero_add, r.start] at h1 h2
    rw [h1,h2,gapSize]
    omega
  | succ m ih =>
    have hm := Nat.mod_lt i (show 0 < q by omega)
    have hd := Nat.div_add_mod i q
    have si := r.digit (i/q) (i%q) hm
    rw [hd] at si
    have step := gap_step hB m
    by_cases e : i%q+1 < q
    · have sj := r.digit (i/q) (i%q+1) e
      rw [← Nat.add_assoc, hd] at sj
      omega
    · have he : q*(i/q+1) = i+1 := by rw [Nat.mul_succ]; omega
      have hj : i/q+1 < q^(m+1) := by
        apply Nat.lt_of_mul_lt_mul_left (a:=q)
        rw [he, ← Nat.pow_succ']
        exact hi
      have h1 := Nat.mul_le_mul_left B (ih (i/q) hj).1
      rw [Nat.mul_succ] at h1
      have h2 := Nat.mul_le_mul_left B (ih (i/q) hj).2
      rw [Nat.mul_add] at h2
      have sj := r.digit (i/q+1) 0 (by omega)
      rw [Nat.add_zero, he, Nat.add_zero] at sj
      omega

theorem strict (r : Radix q B s) (i j : Nat) (h : i < j) : s i < s j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have adj := (r.adjacent (j+1) j (Nat.lt_trans
      (show j+1 < j+1+1 by omega) (Nat.lt_pow_self r.base))).1
    by_cases eq : i = j
    · rw [eq]; exact adj
    · exact Nat.lt_trans (ih (by omega)) adj

theorem mono (r : Radix q B s) (i j : Nat) (h : i ≤ j) : s i ≤ s j := by
  by_cases eq : i = j
  · rw [eq]; exact Nat.le_refl _
  · exact Nat.le_of_lt (r.strict i j (by omega))

theorem small_block (r : Radix q B s) (m a i j : Nat)
    (lo : a*q^m ≤ i) (hi : j < (a+1)*q^m) : s j ≤ s i + diameter q B m := by
  have hq := r.base
  have hp := Nat.pow_pos (n:=m) (show 0 < q by omega)
  rw [Nat.succ_mul] at hi
  have h1 := r.mono (q^m*a+0) i (by rw [Nat.add_zero,Nat.mul_comm]; exact lo)
  have h2 := r.mono j (q^m*a+(q^m-1)) (by rw [Nat.mul_comm]; omega)
  rw [r.split m a 0 hp, r.start] at h1
  rw [r.split m a _ (by omega)] at h2
  have last := r.reflect m 0 hp
  rw [r.start, Nat.sub_zero] at last
  omega

theorem boundary (r : Radix q B s) (m a i : Nat) (hi : i < a*q^m) :
    s i + gapSize q B m ≤ s (a*q^m) := by
  have hq := r.base
  have hp := Nat.pow_pos (n:=m) (show 0 < q by omega)
  have ha : 0 < a := by
    apply Decidable.byContradiction
    intro h
    rw [show a=0 by omega, Nat.zero_mul] at hi
    omega
  have endBlock := r.small_block m (a-1) ((a-1)*q^m) i (Nat.le_refl _)
    (by rw [Nat.sub_add_cancel ha]; exact hi)
  have step := Nat.mul_le_mul_left (B^m) (r.strict (a-1) a (by omega))
  rw [Nat.mul_succ] at step
  have start (x : Nat) : s (x*q^m) = B^m*s x := by
    have := r.split m x 0 hp
    rw [Nat.add_zero, r.start, Nat.add_zero, Nat.mul_comm (q^m) x] at this
    exact this
  rw [start] at endBlock
  rw [start]
  have := gap_diameter r.bigger m
  omega

/-- The assumptions are exactly the finite size and separation checks
    used in the paper. The variable m here is one less than the number of
    low digits, so that the largest internal gap is g_m. -/
theorem local_block (r : Radix q B s) {L t k m a T : Nat} (hk : 0 < k)
    (large : k < q^t) (digits : t ≤ m+1)
    (margin : gapSize q B m + 2*diameter q B t ≤ L)
    (cutoff : s (a*q^(m+1)+(q^(m+1)-1))+L ≤ T) :
    Block (fun i => s (a*q^(m+1)+i)) (q^(m+1)) k L T (s k-s (k-1)) := by
  have hq := r.base
  have hn := Nat.lt_of_lt_of_le large (Nat.pow_le_pow_right (by omega) digits)
  have trans (i : Nat) (hi : i < q^(m+1)) :
      s (a*q^(m+1)+i) = B^(m+1)*s a+s i := by
    rw [Nat.mul_comm a]; exact r.split _ _ _ hi
  have length := r.reflect t k large
  have pos := (gap_step r.bigger m).1
  constructor
  · intro i j ij _
    exact r.mono _ _ (by omega)
  · refine ⟨2*(B^(m+1)*s a)+diameter q B (m+1), ?_⟩
    intro i hi
    rw [trans i hi, trans _ (by omega)]
    have := r.reflect (m+1) i hi
    omega
  · rw [trans k hn, trans _ (by omega), r.start]
    omega
  · have span := span_of_small_blocks (s:=s) (n:=q^(m+1)) (N:=q^t)
      (k:=k) large margin
      (fun b i j lo _ hi _ => r.small_block t b i j lo hi)
      (fun i hi => (r.adjacent m i hi).2)
    intro i hi
    rw [trans _ hi, trans i (by omega)]
    have := span i hi
    omega
  · exact cutoff
  · rw [trans _ hn, trans _ (by omega)]
    omega

/-- Finite version of (5), with no hypothesis about individual windows.
    V is the total number of radix-B digits, m+1 the number of low digits
    retained in each block. T covers the degree range of the polynomial. -/
theorem window_formula (r : Radix q B s) {V L t k m T : Nat}
    (hk : 0 < k) (large : k < q^t) (digits : t ≤ m+1) (enough : m+1 ≤ V)
    (margin : gapSize q B m + 2*diameter q B t ≤ L)
    (splitGap : m+1 < V → L ≤ gapSize q B (m+1))
    (cutoff : s (q^V-1)+L ≤ T) :
    windowCount s (q^V) L k T = 2*(s k-s (k-1))*q^(V-(m+1)) := by
  have hq := r.base
  have hn := Nat.lt_of_lt_of_le large (Nat.pow_le_pow_right (by omega) digits)
  have count := Nat.pow_sub_mul_pow q enough
  rw [← count]
  apply count_separated_blocks (fun i j ij _ => r.mono i j ij) hk hn
  · intro a ha
    apply r.local_block hk large digits margin
    have endIndex := Nat.mul_le_mul_right (q^(m+1)) ha
    rw [Nat.succ_mul, count] at endIndex
    have ge := r.mono (a*q^(m+1)+(q^(m+1)-1)) (q^V-1) (by omega)
    omega
  · intro a ha i hi
    by_cases e : m+1 < V
    · have upper := r.boundary (m+1) a i hi
      have lo := splitGap e
      omega
    · rw [show V-(m+1)=0 by omega, Nat.pow_zero] at ha
      rw [show a=0 by omega, Nat.zero_mul] at hi
      omega

end Radix

/-- Read the base-q digits of a natural number in base B. -/
def readDigits (q B : Nat) (hq : 2 ≤ q) : Nat → Nat
  | 0 => 0
  | n+1 => B*readDigits q B hq ((n+1)/q) + (n+1)%q
termination_by n => n
decreasing_by exact Nat.div_lt_self (by omega) hq

theorem readDigits_radix {q B : Nat} (hq : 2 ≤ q) (hB : q < B) :
    Radix q B (readDigits q B hq) := by
  refine ⟨hq, hB, by rw [readDigits], ?_⟩
  intro i j hj
  have step (n : Nat) : readDigits q B hq n =
      B*readDigits q B hq (n/q)+n%q := by
    cases n with
    | zero => simp [readDigits]
    | succ n => rw [readDigits]
  rw [step (q*i+j), Nat.mul_add_div (by omega : 0 < q), Nat.div_eq_of_lt hj,
      Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

theorem gap_mono {q B a b : Nat} (hB : q < B) (h : a ≤ b) :
    gapSize q B a ≤ gapSize q B b := by
  induction b with
  | zero =>
    rw [show a=0 by omega]
    exact Nat.le_refl _
  | succ b ih =>
    by_cases eq : a = b+1
    · rw [eq]
      exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (gap_step hB b).2.1

/-- Specialization to the paper's h,V. The hypotheses are finite
    inequalities, independent of logarithms or unit equations. Choosing
    L = q^U and h as in Section 4.1 gives equation (5) whenever the
    separation conditions hold. -/
theorem finite_count {q B V L t k h : Nat} (hq : 2 ≤ q) (hB : q < B)
    (hk : 0 < k) (large : k < q^t) (digits : t ≤ min h V)
    (margin : gapSize q B (h-1) + 2*diameter q B t ≤ L)
    (splitGap : L ≤ gapSize q B h) :
    let s := readDigits q B hq
    windowCount s (q^V) L k (s (q^V-1)+L) =
      2*(s k-s (k-1))*q^(V-h) := by
  let s := readDigits q B hq
  have r : Radix q B s := readDigits_radix hq hB
  have pt : 0 < t := by
    by_cases e : t = 0
    · rw [e, Nat.pow_zero] at large
      omega
    · omega
  let m := min h V - 1
  have me : m+1 = min h V := by unfold m; omega
  have gap := gap_mono hB (show m ≤ h-1 by omega)
  have res := r.window_formula (V:=V) (m:=m) (L:=L) (T:=s (q^V-1)+L)
    hk large (by omega) (by omega) (by omega)
    (by intro lt; rw [show m+1 = h by omega]; exact splitGap) (Nat.le_refl _)
  rw [show V-(m+1) = V-h by omega] at res
  exact res

end SolvedMath.Coefficients
