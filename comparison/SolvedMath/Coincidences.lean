import Std

/-!
# Consecutive shifts, Section 4 (Theorem 4)

This file proves the infinitude, sparse counting bound and unbounded gaps
of the set specified by the stopping rule in (7). It also proves that
the two explicit A rows in the proof coincide exactly on this set. The
identification of those rows with the original complementary equations
remains informal. Other offsets and sign densities are outside this file.
-/

namespace SolvedMath.Coincidences

/-- Does iteration of P stop at zero? -/
def hit (n : Nat) : Bool :=
  if n % 3 = 0 then decide (n = 0)
  else if n % 3 = 1 then hit (n / 3) else hit (2 * (n / 3) + 1)
termination_by n
decreasing_by all_goals omega

/-- The zero case of (7), excluding n = 0. -/
def marked (n : Nat) : Prop := ∃ m, 0 < m ∧ n = 3*m ∧ hit m = true

theorem next_hit (n : Nat) : hit (3*n+1) = hit n := by
  rw [hit, if_neg (by omega), if_pos (by omega)]
  congr 1
  omega

theorem arbitrarily_large (N : Nat) : ∃ n, N < n ∧ hit n = true := by
  induction N with
  | zero => exact ⟨1, by decide, by rw [show 1 = 3*0+1 from rfl, next_hit, hit]; decide⟩
  | succ N ih =>
    obtain ⟨n, hn, he⟩ := ih
    exact ⟨3*n+1, by omega, (next_hit n).trans he⟩

theorem infinitely_many (N : Nat) : ∃ n, N < n ∧ marked n := by
  obtain ⟨m, hm, he⟩ := arbitrarily_large N
  exact ⟨3*m, by omega, m, by omega, rfl, he⟩

/-- Number of true entries among indices i < n. -/
def count (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => count f n + if f n then 1 else 0

private theorem triples (f : Nat → Bool) (n : Nat) :
    count f (3*n) = count (fun x => f (3*x)) n +
      count (fun x => f (3*x+1)) n + count (fun x => f (3*x+2)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ]
    simp only [count, ih]
    omega

private theorem zero_branch (a b : Nat) (ha : a % 3 ≠ 0) (hb : b % 3 = 0)
    (n : Nat) : count (fun x => hit (3*(a*x)+b)) n ≤ 1 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [count]
    by_cases h : n = 0
    · subst n; rw [count]; split <;> omega
    · have hp := Nat.mul_pos (show 0 < a by omega) (show 0 < n by omega)
      have : hit (3*(a*n)+b) = false := by
        rw [hit, if_pos (by omega), decide_eq_false (by omega)]
      simp [this, ih]

private theorem branch (d : Nat)
    (ih : ∀ a b : Nat, a % 3 ≠ 0 →
      count (fun x => hit (a*x+b)) (3^d) + 1 ≤ 2^(d+1))
    (a b : Nat) (ha : a % 3 ≠ 0) :
    count (fun x => hit (3*(a*x)+b)) (3^d) ≤
      if b%3 = 0 then 1 else 2^(d+1) - 1 := by
  split
  · exact zero_branch a b ha ‹_› _
  · by_cases hb : b%3 = 1
    · have step : (fun x => hit (3*(a*x)+b)) = (fun x => hit (a*x+b/3)) := by
        funext x
        rw [hit, if_neg (by omega), if_pos (by omega)]
        congr 1
        omega
      rw [step]
      have := ih a (b/3) ha
      omega
    · have step : (fun x => hit (3*(a*x)+b)) =
          (fun x => hit ((2*a)*x+(2*(b/3)+1))) := by
        funext x
        rw [hit, if_neg (by omega), if_neg (by omega), Nat.mul_assoc]
        congr 1
        omega
      rw [step]
      have := ih (2*a) (2*(b/3)+1) (by omega)
      omega

/-- Stronger bound on arithmetic progressions of stride coprime to 3.
Each split has one branch with at most one hit and two recursive branches. -/
theorem progression_bound (d : Nat) : ∀ a b : Nat, a % 3 ≠ 0 →
    count (fun x => hit (a*x+b)) (3^d) + 1 ≤ 2^(d+1) := by
  induction d with
  | zero =>
    intro a b _
    simp only [Nat.pow_zero, Nat.pow_one, count]
    split <;> omega
  | succ d ih =>
    intro a b ha
    rw [Nat.pow_succ 3, Nat.mul_comm (3^d), triples, Nat.pow_succ 2]
    have h₀ := branch d ih a b ha
    have h₁ := branch d ih a (a+b) ha
    have h₂ := branch d ih a (a*2+b) ha
    have hx (x : Nat) : a * (3*x) = 3 * (a*x) := Nat.mul_left_comm _ _ _
    simp only [Nat.mul_add, hx, Nat.mul_one, Nat.add_assoc]
    rw [Nat.mul_comm a 2] at h₂ ⊢
    have hp : 0 < 2^d := Nat.pow_pos (by decide)
    have hz : b%3=0 ∨ (a+b)%3=0 ∨ (2*a+b)%3=0 := by
      have ha' : a%3 = 1 ∨ a%3 = 2 := by omega
      have hb' : b%3 = 0 ∨ b%3 = 1 ∨ b%3 = 2 := by omega
      rcases ha' with h|h <;> rcases hb' with g|g|g <;> omega
    split at h₀ <;> split at h₁ <;> split at h₂ <;> omega

theorem sparse (d : Nat) : count hit (3^d) + 1 ≤ 2^(d+1) := by
  simpa using progression_bound d 1 0 (by decide)

private theorem monotone_count {l u : Nat} (h : l ≤ u) : count hit l ≤ count hit u := by
  induction u with
  | zero => have : l = 0 := by omega
            subst l; exact Nat.le_refl _
  | succ u ih =>
    by_cases hl : l ≤ u
    · rw [count]; have := ih hl; omega
    · have : l = u+1 := by omega
      subst l; exact Nat.le_refl _

/-- A bound at any cutoff can be read off from its next enclosing power of 3. -/
theorem sparse_up_to {N d : Nat} (h : N ≤ 3^d) :
    count hit N + 1 ≤ 2^(d+1) :=
  Nat.le_trans (Nat.succ_le_succ (monotone_count h)) (sparse d)

private theorem exponential (d : Nat) : (d+2)*2^d ≤ 2*3^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc (d+1+2)]
    simp only [Nat.add_mul] at *
    omega

private theorem lower_count (g : Nat)
    (h : ∀ i, ∃ n, i ≤ n ∧ n < i+g ∧ hit n = true) (k : Nat) :
    k ≤ count hit (k*g) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨n, hlo, hup, hn⟩ := h (k*g)
    have h₁ := monotone_count hlo
    have h₂ := monotone_count (show n+1 ≤ k*g+g by omega)
    rw [count, hn, if_pos rfl] at h₂
    rw [Nat.succ_mul]
    omega

theorem empty_interval (g : Nat) :
    ∃ i, ∀ n, i ≤ n → n < i+g → hit n = false := by
  apply Classical.byContradiction
  intro no
  have h : ∀ i, ∃ n, i ≤ n ∧ n < i+g ∧ hit n = true := by
    intro i
    apply Classical.byContradiction
    intro hi
    apply no
    refine ⟨i, ?_⟩
    intro n hlo hup
    cases hv : hit n with
    | false => rfl
    | true => exact False.elim (hi ⟨n,hlo,hup,hv⟩)
  have lo := lower_count g h (2^(4*g+1))
  have ub : 2^(4*g+1)*g ≤ 3^(4*g) := by
    have hpow := exponential (4*g)
    rw [Nat.add_mul, Nat.mul_assoc] at hpow
    rw [Nat.pow_succ, Nat.mul_comm _ g, Nat.mul_comm (2^(4*g)) 2, ← Nat.mul_assoc]
    rw [Nat.mul_comm g 2, Nat.mul_assoc]
    omega
  have hu := sparse_up_to ub
  omega

private theorem last_hit (i : Nat) (hi : 1 ≤ i) :
    ∃ m, 0 < m ∧ m ≤ i ∧ hit m = true ∧
      ∀ x, m < x → x ≤ i → hit x = false := by
  induction i with
  | zero => omega
  | succ i ih =>
    cases h : hit (i+1) with
    | true => exact ⟨i+1,by omega,by omega,h,by intros; omega⟩
    | false =>
      have hi' : 1 ≤ i := by
        by_cases hz : i = 0
        · subst i
          rw [show 0+1 = 3*0+1 from rfl, next_hit, hit] at h
          contradiction
        · omega
      obtain ⟨m,hm,hu,he,hf⟩ := ih hi'
      refine ⟨m,hm,by omega,he,?_⟩
      intro x hx hu'
      by_cases hl : x ≤ i
      · exact hf x hx hl
      · have : x = i+1 := by omega
        exact this.symm ▸ h

private theorem next_after (i N : Nat) (hN : hit N = true) (hi : i < N) :
    ∃ n, i < n ∧ hit n = true ∧ ∀ x, i < x → x < n → hit x = false := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases hp : ∃ x, i < x ∧ x < N ∧ hit x = true
    · obtain ⟨x,hx,hu,he⟩ := hp
      exact ih x hu he hx
    · refine ⟨N,hi,hN,?_⟩
      intro x hx hu
      cases hv : hit x with
      | false => rfl
      | true => exact False.elim (hp ⟨x,hx,hu,hv⟩)

/-- For every requested length there is a strictly larger *consecutive*
gap in the set of indices given by (7), not just a pair far apart. -/
theorem unbounded_gaps (g : Nat) :
    ∃ a b, marked a ∧ marked b ∧ a+g < b ∧
      ∀ x, a < x → x < b → ¬ marked x := by
  obtain ⟨i,hole⟩ := empty_interval (g+1)
  have hi : i ≥ 1 := by
    by_cases hz : i = 0
    · have bad := hole 0 (by omega) (by omega)
      rw [hit] at bad
      contradiction
    · omega
  obtain ⟨m,hm,hu,he,hf⟩ := last_hit i hi
  obtain ⟨N,hN,hv⟩ := arbitrarily_large i
  obtain ⟨n,hn,hne,hnf⟩ := next_after i N hv hN
  have hgap : i+(g+1) ≤ n := by
    by_cases hx : n < i+(g+1)
    · have := hole n (by omega) hx
      rw [hne] at this; contradiction
    · omega
  refine ⟨3*m,3*n,⟨m,hm,rfl,he⟩,⟨n,by omega,rfl,hne⟩,by omega,?_⟩
  intro x hmx hxn hmark
  obtain ⟨y,_,hy,hey⟩ := hmark
  by_cases low : y ≤ i
  · have := hf y (by omega) low
    rw [hey] at this; contradiction
  · have := hnf y (by omega) (by omega)
    rw [hey] at this; contradiction

/-- The two bit rows u and v in the proof of Theorem 4 are obtained
by setting seed to true and false respectively. -/
def bit (seed : Bool) (m : Nat) : Bool :=
  if m % 3 = 0 then (if m = 0 then true else seed)
  else if m % 3 = 1 then !(bit seed (m / 3)) else !(bit seed (2 * (m / 3) + 1))
termination_by m
decreasing_by all_goals omega

theorem same_bits (m : Nat) : bit true m = bit false m ↔ hit m = true := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [bit.eq_def true m, bit.eq_def false m, hit.eq_def m]
    by_cases hz : m % 3 = 0
    · by_cases hm : m = 0 <;> simp [hz,hm]
    · by_cases ho : m % 3 = 1
      · simp [hz,ho,ih (m/3) (by omega)]
      · simp [hz,ho,ih (2*(m/3)+1) (by omega)]

/-- The two explicit A rows in the Section 4 table after restoring
the term 7i+1. The offset is 6 for true and 7 for false. -/
def row (seed : Bool) (i : Nat) : Nat :=
  7*i + 1 + (if i = 0 then (if seed then 7 else 8)
    else if i%3 = 0 then 6 + (bit seed (i/3)).toNat
    else if seed then 6 else 7)

theorem row_equal (i : Nat) : row true i = row false i ↔ marked i := by
  by_cases h : i = 0
  · subst i
    simp [row,marked]
    intros; omega
  by_cases hm : i%3 = 0
  · have hM : marked i ↔ hit (i/3) = true := by
      constructor
      · rintro ⟨m,_,he,ht⟩
        rwa [show i/3=m by omega]
      · intro ht; exact ⟨i/3,by omega,by omega,ht⟩
    rw [hM,← same_bits]
    cases hu : bit true (i/3) <;> cases hv : bit false (i/3) <;>
      simp [row,h,hm,hu,hv]
  · have hM : ¬ marked i := by
      rintro ⟨m,_,he,_⟩
      omega
    simp [row,h,hm,hM]

theorem row_gaps (g : Nat) :
    ∃ a b, row true a = row false a ∧ row true b = row false b ∧
    a+g < b ∧ ∀ x, a < x → x < b → row true x ≠ row false x := by
  simpa only [row_equal, ne_eq] using unbounded_gaps g

def coincide (i : Nat) : Bool := decide (row true i = row false i)

/-- At most one coincidence in each block of three, and only at a hit. -/
theorem count_triples (n : Nat) : count coincide (3*n) ≤ count hit n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have h₁ : coincide (3*n+1) = false := by
      apply decide_eq_false
      rw [row_equal]
      rintro ⟨m,_,he,_⟩; omega
    have h₂ : coincide (3*n+2) = false := by
      apply decide_eq_false
      rw [row_equal]
      rintro ⟨m,_,he,_⟩; omega
    have h₀ : coincide (3*n) = true → hit n = true := by
      intro hc
      have eq : row true (3*n) = row false (3*n) := of_decide_eq_true hc
      obtain ⟨m,_,he,hh⟩ := (row_equal _).mp eq
      rwa [show n=m by omega]
    rw [Nat.mul_succ]
    simp only [count,h₁,h₂, Bool.false_eq_true, ↓reduceIte]
    by_cases hc : coincide (3*n) = true
    · simp [hc,h₀ hc,ih]
    · simp [hc]
      split <;> omega

theorem row_sparse {N d : Nat} (h : N ≤ 3^d) :
    count coincide (3*N)+1 ≤ 2^(d+1) :=
  Nat.le_trans (Nat.succ_le_succ (count_triples N)) (sparse_up_to h)

end SolvedMath.Coincidences
