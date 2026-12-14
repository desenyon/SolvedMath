import Std

/-!
# Gap frequencies, Sections 2 and 3

For the paper's recursively defined mark, this file proves the block equation,
the unique complementary solution, the exact gap set and the density
in an integer epsilon formulation. It does not prove the individual
limiting frequencies, the nonautomaticity result or the parameter extensions.
-/
namespace SolvedMath.Gaps

/-- The mark of block n. Both nonconstant branches decrease the index. -/
def mark (n : Nat) : Bool :=
  if n % 3 = 0 then false
  else if n % 3 = 1 then !(mark (n / 3))
  else !(mark (2 * (n / 3) + 1))
termination_by n
decreasing_by all_goals omega

theorem zero (j : Nat) : mark (3*j) = false := by
  rw [mark]; simp

theorem one (j : Nat) : mark (3*j+1) = !(mark j) := by
  rw [mark, if_neg (by omega), if_pos (by omega), show (3*j+1)/3 = j by omega]

theorem two (j : Nat) : mark (3*j+2) = !(mark (2*j+1)) := by
  rw [mark, if_neg (by omega), if_neg (by omega), show (3*j+2)/3 = j by omega]

def A (n : Nat) := 4*n + 2 + (mark n).toNat
def B (n : Nat) :=
  if n % 3 = 0 then 4*(n/3)+1
  else if n % 3 = 1 then 4*(n/3)+3-(mark (n/3)).toNat
  else 4*(n/3)+4

theorem block (j : Nat) :
    B (3*j) = 4*j+1 ∧ B (3*j+1) = 4*j+3-(mark j).toNat ∧ B (3*j+2) = 4*j+4 := by
  unfold B
  rw [show (3*j+1)/3 = j by omega]
  simp [show (3*j+1)%3=1 by omega, show (3*j+2)%3=2 by omega, show (3*j+2)/3=j by omega]

/-- In each block exactly one integer is assigned to A and three to B. -/
theorem partition (j : Nat) :
    (A j = 4*j+2 ∧ B (3*j+1) = 4*j+3) ∨
    (A j = 4*j+3 ∧ B (3*j+1) = 4*j+2) := by
  rw [(block j).2.1]
  unfold A
  cases mark j <;> simp [Bool.toNat] <;> omega

/-- The explicit construction satisfies the complementary equation. -/
theorem equation (n : Nat) : A n = B n + B (2*n) := by
  unfold A
  let j := n/3
  have h : n=3*j ∨ n=3*j+1 ∨ n=3*j+2 := by unfold j; omega
  rcases h with h|h|h
  · rw [h, zero, (block j).1, show 2*(3*j)=3*(2*j) by omega, (block (2*j)).1]
    simp [Bool.toNat]; omega
  · rw [h, one, (block j).2.1, show 2*(3*j+1)=3*(2*j)+2 by omega, (block (2*j)).2.2]
    cases mark j <;> simp [Bool.toNat] <;> omega
  · rw [h, two, (block j).2.2, show 2*(3*j+2)=3*(2*j+1)+1 by omega, (block (2*j+1)).2.1]
    cases mark (2*j+1) <;> simp [Bool.toNat] <;> omega

theorem marks (j : Nat) : mark (9*j+1) = true ∧ mark (9*j+5) = true := by
  rw [show 9*j+1=3*(3*j)+1 by omega, one, zero,
      show 9*j+5=3*(3*j+1)+2 by omega, two, show 2*(3*j+1)+1=3*(2*j+1) by omega, zero]
  decide

/-- Every open interval (i,i+6) contains a mark. -/
theorem nextMark (i : Nat) : ∃ j, i < j ∧ j ≤ i+5 ∧ mark j = true := by
  let m := i/9
  have h : 9*m ≤ i ∧ i < 9*m+9 := by unfold m; omega
  by_cases h1 : i < 9*m+1
  · exact ⟨_, h1, by omega, (marks m).1⟩
  by_cases h2 : i < 9*m+5
  · exact ⟨_, h2, by omega, (marks m).2⟩
  exact ⟨9*(m+1)+1, by omega, by omega, (marks (m+1)).1⟩

def Gap (i d : Nat) : Prop :=
  0 < d ∧ mark i = true ∧ mark (i+d) = true ∧
  ∀ j, i < j → j < i+d → mark j = false

theorem gap_le {i d : Nat} (h : Gap i d) : d ≤ 5 := by
  obtain ⟨j,ij,j5,hj⟩ := nextMark i
  by_cases lim : d ≤ 5
  · exact lim
  have := h.2.2.2 j ij (by omega)
  simp_all

/-- The five witnesses of the paper and the uniform upper bound. -/
theorem gap_iff (d : Nat) : (∃ i, Gap i d) ↔ 1 ≤ d ∧ d ≤ 5 := by
  constructor
  · rintro ⟨i,h⟩; exact ⟨h.1, gap_le h⟩
  · intro hd
    have cases : d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 := by omega
    rcases cases with h|h|h|h|h <;> subst d
    · refine ⟨13, by decide, ?_, ?_, ?_⟩
      · simp [mark]
      · simp [mark]
      · intros; omega
    · refine ⟨5, by decide, ?_, ?_, ?_⟩
      · simp [mark]
      · simp [mark]
      · intro j hj hl; have : j = 6 := by omega
        rw [this]; simp [mark]
    · refine ⟨7, by decide, ?_, ?_, ?_⟩
      · simp [mark]
      · simp [mark]
      · intro j hj hl; have : j = 8 ∨ j = 9 := by omega
        rcases this with rfl|rfl <;> simp [mark]
    · refine ⟨1, by decide, ?_, ?_, ?_⟩
      · simp [mark]
      · simp [mark]
      · intro j hj hl; have : j = 2 ∨ j = 3 ∨ j = 4 := by omega
        rcases this with rfl|rfl|rfl <;> simp [mark]
    · refine ⟨68, by decide, ?_, ?_, ?_⟩
      · simp [mark]
      · simp [mark]
      · intro j hj hl; have : j=69 ∨ j=70 ∨ j=71 ∨ j=72 := by omega
        rcases this with rfl|rfl|rfl|rfl <;> simp [mark]


/-- Number of marks in the n terms a, a+d, ..., a+(n-1)d. -/
def count (a d : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => count a d n + (mark (a+d*n)).toNat

/-- Five times the count, centered at the proposed density 2/5. -/
def err (a d n : Nat) : Int := 5*(count a d n : Int) - 2*(n:Int)

theorem err_succ (a d n : Nat) :
    err a d (n+1) = err a d n + 5*((mark (a+d*n)).toNat : Int) - 2 := by
  unfold err; rw [count]; omega

theorem group (a d n : Nat) :
    err a d (3*n) =
      err a (3*d) n + err (a+d) (3*d) n + err (a+2*d) (3*d) n := by
  induction n with
  | zero => simp [err,count]
  | succ n ih =>
    rw [show 3*(n+1)=3*n+1+1+1 by omega, err_succ, err_succ, err_succ, ih,
        err_succ a (3*d), err_succ (a+d) (3*d), err_succ (a+2*d) (3*d)]
    simp only [Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm d 3]
    rw [show a + (3 * (d * n) + d) = a + d + 3 * (d*n) by omega,
        show a + (3 * (d * n) + d * 2) = a + 2*d + 3 * (d*n) by omega]
    omega

theorem branch0 (a d n : Nat) :
    err (3*a) (3*d) n = -2*(n:Int) := by
  induction n with
  | zero => simp [err,count]
  | succ n ih =>
    rw [err_succ, ih, show 3*a+3*d*n=3*(a+d*n) by rw [Nat.mul_add,Nat.mul_assoc],zero]
    simp [Bool.toNat]; omega

theorem branch1 (a d n : Nat) :
    err (3*a+1) (3*d) n = (n:Int) - err a d n := by
  induction n with
  | zero => simp [err,count]
  | succ n ih =>
    rw [err_succ, ih, err_succ a d, show 3*a+1+3*d*n=3*(a+d*n)+1 by
        rw [Nat.mul_add,Nat.mul_assoc]; omega, one]
    cases mark (a+d*n) <;> simp [Bool.toNat] <;> omega

theorem branch2 (a d n : Nat) :
    err (3*a+2) (3*d) n = (n:Int) - err (2*a+1) (2*d) n := by
  induction n with
  | zero => simp [err,count]
  | succ n ih =>
    rw [err_succ, ih, err_succ (2*a+1) (2*d), show 3*a+2+3*d*n=3*(a+d*n)+2 by
        rw [Nat.mul_add,Nat.mul_assoc]; omega, two, show 2*(a+d*n)+1=2*a+1+2*d*n by
        rw [Nat.mul_add,Nat.mul_assoc]; omega]
    cases mark (2*a+1+2*d*n) <;> simp [Bool.toNat] <;> omega

theorem majorant (a d n r : Nat) (hd : d%3 ≠ 0)
    (ih : ∀ b e, e%3 ≠ 0 → (err b e n).natAbs ≤ r) :
    (err a d (3*n)).natAbs ≤ 2*r := by
  have split (u : Nat) :
      (u%3=0 → err u (3*d) n = -2*(n:Int)) ∧
      (u%3≠0 → (err u (3*d) n - (n:Int)).natAbs ≤ r) := by
    constructor
    · intro h
      have := branch0 (u/3) d n
      rwa [show 3*(u/3)=u by omega] at this
    · intro h
      by_cases h' : u%3=1
      · have ht := branch1 (u/3) d n
        rw [show 3*(u/3)+1=u by omega] at ht
        have hp := ih (u/3) d hd
        omega
      · have ht := branch2 (u/3) d n
        rw [show 3*(u/3)+2=u by omega] at ht
        have hp := ih (2*(u/3)+1) (2*d) (by omega)
        omega
  rw [group]
  have h0 := split a
  have h1 := split (a+d)
  have h2 := split (a+2*d)
  rcases (show (a%3=0 ∧ (a+d)%3≠0 ∧ (a+2*d)%3≠0) ∨
      (a%3≠0 ∧ (a+d)%3=0 ∧ (a+2*d)%3≠0) ∨
      (a%3≠0 ∧ (a+d)%3≠0 ∧ (a+2*d)%3=0) by
        have ha : a%3=0 ∨ a%3=1 ∨ a%3=2 := by omega
        have hd2 : d%3=1 ∨ d%3=2 := by omega
        rcases ha with ha|ha|ha <;> rcases hd2 with hd2|hd2 <;> omega) with w|w|w
  · have := h0.1 w.1; have := h1.2 w.2.1; have := h2.2 w.2.2; omega
  · have := h0.2 w.1; have := h1.1 w.2.1; have := h2.2 w.2.2; omega
  · have := h0.2 w.1; have := h1.2 w.2.1; have := h2.1 w.2.2; omega

/-- Uniform bound on every arithmetic progression with step prime to three. -/
theorem power_bound (t a d : Nat) (hd : d%3 ≠ 0) :
    (err a d (3^t)).natAbs ≤ 3*2^t := by
  induction t generalizing a d with
  | zero =>
    simp [err,count]
    cases mark a <;> decide
  | succ t ih =>
    rw [Nat.pow_succ, Nat.mul_comm (3^t), Nat.pow_succ]
    have := majorant a d (3^t) (3*2^t) hd ih
    omega

theorem err_append (a n k : Nat) :
    err a 1 (n+k) = err a 1 n + err (a+n) 1 k := by
  induction k with
  | zero => simp [err, count]
  | succ k ih =>
    rw [← Nat.add_assoc, err_succ, ih, err_succ (a+n) 1]
    simp only [Nat.one_mul, Nat.add_assoc]
    omega

theorem rough (a n : Nat) : (err a 1 n).natAbs ≤ 3*n := by
  induction n with
  | zero => simp [err, count]
  | succ n ih =>
    rw [err_succ]
    cases mark (a+1*n) <;> simp [Bool.toNat] <;> omega

theorem geo (t : Nat) : (t+2)*2^t ≤ 2*3^t := by
  induction t with
  | zero => decide
  | succ t ih =>
    have h := Nat.mul_le_mul_right (2^t) (show 2 ≤ t+2 by omega)
    rw [Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc, show t+1+2=t+2+1 by omega,
        Nat.add_mul, Nat.one_mul]
    omega

/-- For any prescribed precision m, the centered count is eventually
at most n/m in absolute value. Thus count(0,1,n)/n tends to 2/5. -/
theorem density (m : Nat) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → m*(5*(count 0 1 n : Int) - 2*(n:Int)).natAbs ≤ n := by
  let t := 12*m
  let q := 3^t
  have hq : 0 < q := Nat.pow_pos (by decide)
  have small : 2*m*(3*2^t) ≤ q := by
    have h := geo (12*m)
    rw [Nat.add_mul, Nat.mul_assoc 12] at h
    unfold q t
    rw [Nat.mul_assoc 2, Nat.mul_left_comm m 3]
    omega
  have alln (n : Nat) : 2*m*(err 0 1 n).natAbs ≤ n + 2*m*(3*q) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hn : n < q
      · have h := Nat.mul_le_mul_left (2*m)
          (Nat.le_trans (rough 0 n) (Nat.mul_le_mul_left 3 (Nat.le_of_lt hn)))
        omega
      · let k := n-q
        have hprev := ih k (by unfold k; omega)
        have hkn : k+q=n := by unfold k; omega
        have hsum := err_append 0 k q
        rw [hkn, Nat.zero_add] at hsum
        have h := Nat.mul_le_mul_left (2*m)
          (Int.natAbs_add_le (err 0 1 k) (err k 1 q))
        rw [Nat.mul_add, ← hsum] at h
        have blockErr : 2*m*(err k 1 q).natAbs ≤ q :=
          Nat.le_trans (Nat.mul_le_mul_left (2*m) (power_bound t k 1 (by decide))) small
        omega
  refine ⟨2*m*(3*q), ?_⟩
  intro n hn
  have h := alln n
  rw [Nat.mul_assoc 2 m] at h
  change m*(err 0 1 n).natAbs ≤ n
  omega


/-- The assumptions on the two increasing rows in Section 1. -/
structure Solution (a b : Nat → Nat) : Prop where
  incA : ∀ i j, i < j → a i < a j
  incB : ∀ i j, i < j → b i < b j
  first : b 0 = 1
  apart : ∀ i j, a i ≠ b j
  cover : ∀ m, 0 < m → (∃ i, a i = m) ∨ (∃ j, b j = m)
  eqn : ∀ i, a i = b i + b (2*i)

theorem boundsA (n : Nat) : 4*n+2 ≤ A n ∧ A n ≤ 4*n+3 := by
  rcases partition n with h|h <;> omega

theorem location (n : Nat) :
    (n=3*(n/3) ∧ B n=4*(n/3)+1) ∨
    (n=3*(n/3)+1 ∧ B n=B (3*(n/3)+1) ∧ 4*(n/3)+2 ≤ B n ∧ B n ≤ 4*(n/3)+3) ∨
    (n=3*(n/3)+2 ∧ B n=4*(n/3)+4) := by
  have t := block (n/3)
  have h : n=3*(n/3) ∨ n=3*(n/3)+1 ∨ n=3*(n/3)+2 := by omega
  rcases h with h|h|h
  · exact Or.inl ⟨h, (congrArg B h).trans t.1⟩
  · have hh := congrArg B h
    rcases partition (n/3) with w|w <;> omega
  · exact Or.inr (Or.inr ⟨h, (congrArg B h).trans t.2.2⟩)

/-- Every positive integer occurs once in the explicit solution. -/
theorem constructed : Solution A B where
  incA i j h := by have hi := boundsA i; have hj := boundsA j; omega
  incB i j h := by
    have hi := location i
    have hj := location j
    omega
  first := (block 0).1
  apart i j := by
    have hi := boundsA i
    rcases location j with h|h|h
    · omega
    · by_cases k : i=j/3
      · subst i; rcases partition (j/3) with w|w <;> omega
      · omega
    · omega
  cover m hm := by
    let j := (m-1)/4
    have e : m=4*j+1 ∨ m=4*j+2 ∨ m=4*j+3 ∨ m=4*j+4 := by unfold j; omega
    rcases e with h|h|h|h
    · exact Or.inr ⟨_, (block j).1.trans h.symm⟩
    · rcases partition j with w|w
      · exact Or.inl ⟨_, w.1.trans h.symm⟩
      · exact Or.inr ⟨_, w.2.trans h.symm⟩
    · rcases partition j with w|w
      · exact Or.inr ⟨_, w.2.trans h.symm⟩
      · exact Or.inl ⟨_, w.1.trans h.symm⟩
    · exact Or.inr ⟨_, (block j).2.2.trans h.symm⟩
  eqn := equation

variable {a b c d : Nat → Nat}

theorem positive (x : Solution a b) (i : Nat) : 0 < b i := by
  have h := x.first
  by_cases i0 : i = 0
  · rw [i0, h]; decide
  · have := x.incB 0 i (by omega); omega

/-- If the rows agree through the earlier terms, the next unused
positive integer cannot be smaller in the first solution. -/
theorem no_smaller (x : Solution a b) (y : Solution c d) (n m : Nat)
    (prev : ∀ i, i < n → a i = c i) (lim : m ≤ 2*n)
    (pref : ∀ j, j < m → b j = d j) : ¬ b m < d m := by
  intro bad
  rcases y.cover (b m) (positive x m) with ⟨i,hi⟩|⟨j,hj⟩
  · have large : b m < c n := by
      have h₁ : d m ≤ d (2*n) := by
        by_cases h : m = 2*n
        · rw [h]; exact Nat.le_refl _
        · have := y.incB m (2*n) (by omega); omega
      have h₂ := positive y n
      rw [y.eqn]; omega
    have small : i < n := by
      by_cases h : n < i
      · have := y.incA n i h; omega
      · by_cases k : n=i
        · subst i; omega
        · omega
    exact x.apart i m ((prev i small).trans hi)
  · have small : j < m := by
      by_cases h : m < j
      · have := y.incB m j h; omega
      · by_cases k : m=j
        · subst j; omega
        · omega
    have := x.incB j m small
    have := pref j small
    omega

theorem prefix_eq (x : Solution a b) (y : Solution c d) (n : Nat)
    (prev : ∀ i, i < n → a i = c i) (m : Nat) (lim : m ≤ 2*n) : b m = d m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have pref : ∀ j, j < m → b j = d j := fun j h => ih j h (by omega)
    have h₁ := no_smaller x y n m prev lim pref
    have h₂ := no_smaller y x n m (fun i h => (prev i h).symm) lim (fun j h => (pref j h).symm)
    omega

theorem unique (x : Solution a b) (y : Solution c d) : a=c ∧ b=d := by
  have same (n : Nat) : a n = c n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rw [x.eqn, y.eqn, prefix_eq x y n ih n (by omega), prefix_eq x y n ih (2*n) (by omega)]
  exact ⟨funext same, funext fun n => prefix_eq x y n (fun i _ => same i) n (by omega)⟩

def markedRow (b : Nat → Nat) (i : Nat) : Bool := decide (b (3*i+1) = 4*i+2)

theorem identify (x : Solution a b) : markedRow b = mark := by
  rw [(unique x constructed).2]
  funext i
  unfold markedRow
  rcases partition i with h|h
  · have h' : mark i = false := by
      have t := h.1
      unfold A at t
      cases e : mark i <;> simp [e, Bool.toNat] at * <;> omega
    rw [h', h.2]; simp
  · have h' : mark i = true := by
      have t := h.1
      unfold A at t
      cases e : mark i <;> simp [e, Bool.toNat] at * <;> omega
    rw [h', h.2]; simp

def rowCount (b : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => rowCount b n + (markedRow b n).toNat

theorem count_eq (x : Solution a b) (n : Nat) : rowCount b n = count 0 1 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rowCount, count, ih, identify x]

/-- Theorem 1 directly from the assumptions on the original sequences.
The second conjunct expresses the limit using positive integer precisions. -/
theorem gap_and_density (x : Solution a b) :
    (∀ g : Nat, (∃ i, 0 < g ∧ markedRow b i = true ∧ markedRow b (i+g) = true ∧
       ∀ j, i < j → j < i+g → markedRow b j = false) ↔ 1 ≤ g ∧ g ≤ 5) ∧
    (∀ m : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n →
      m*(5*(rowCount b n : Int) - 2*(n:Int)).natAbs ≤ n) := by
  constructor
  · rw [identify x]; exact gap_iff
  · intro m
    obtain ⟨N,h⟩ := density m
    refine ⟨N, fun n hn => ?_⟩
    rw [count_eq x]; exact h n hn

end SolvedMath.Gaps
