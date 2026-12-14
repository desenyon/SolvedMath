import Std

/-!
# First parity imbalance for a forbidden binary word

For every nonempty binary word f[0:m] this file proves Theorem 1 and
Corollary 2 of the paper, including the two signed counting partitions in
Lemma 4, the period classification of Lemma 3 and the inverse coefficients.
The final theorems binary_criterion, binary_first and binary_sharp use a
recursive signed sum of avoidance indicators. No counting hypothesis is
needed. In this encoding a power of an unbordered word is a tiling by a
period dividing m whose initial block has no shorter positive period.
The root-growth and general-alphabet arguments in Section 5 are not included.
-/

namespace SolvedMath.Parity

/-- Zero-based indexing. We allow shift zero for the constant term of D. -/
def Period (f : Nat → Bool) (m j : Nat) : Prop :=
  j ≤ m ∧ ∀ i, i + j < m → f i = f (i+j)

/-- The smallest strictly positive period of f[0:m]. -/
structure Least (f : Nat → Bool) (m p : Nat) : Prop where
  pos : 0 < p
  per : Period f m p
  least : ∀ j, 0 < j → Period f m j → p ≤ j

/-- The least period outside the progression 0,p,2p,... . -/
structure Off (f : Nat → Bool) (m p q : Nat) : Prop where
  per : Period f m q
  outside : ¬ p ∣ q
  earlier : ∀ j, j < q → Period f m j → p ∣ j

/-- A word of length m tiled by its initial block of length r, which
has no proper positive period (equivalently, no nonempty proper border). -/
def Pure (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ r, 0 < r ∧ r ∣ m ∧ Period f m r ∧
        ∀ j, 0 < j → j < r → ¬ Period f r j

variable {f : Nat → Bool} {m p q : Nat}

theorem per_zero (f : Nat → Bool) (m : Nat) : Period f m 0 :=
  ⟨Nat.zero_le _, by intros; rfl⟩

theorem per_full (f : Nat → Bool) (m : Nat) : Period f m m :=
  ⟨Nat.le_refl _, by intros; omega⟩

theorem per_add {a b : Nat} (ha : Period f m a) (hb : Period f m b)
    (he : a+b ≤ m) : Period f m (a+b) := by
  refine ⟨he, ?_⟩
  intro i hi
  rw [ha.2 i (by omega), ← Nat.add_assoc]
  exact hb.2 _ (by omega)

theorem per_multiple (hp : Least f m p) {j : Nat} (hd : p ∣ j) (hj : j ≤ m) :
    Period f m j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h : j = 0
    · subst j; exact per_zero _ _
    have hle := Nat.le_of_dvd (by omega : 0 < j) hd
    have hpos := hp.pos
    have prev := ih (j-p) (by omega) (Nat.dvd_sub hd (Nat.dvd_refl p)) (by omega)
    have step := per_add prev hp.per (by omega)
    rwa [Nat.sub_add_cancel hle] at step

theorem Off.gt (h : Off f m p q) (hp : Least f m p) : p < q := by
  have hn : q ≠ 0 := fun e => h.outside (by simp [e])
  have hl := hp.least q (by omega) h.per
  have hne : p ≠ q := fun e => h.outside (by simp [e])
  omega

/-- Lemma 3, the strict period inequality. Subtracting p from q
would give an earlier period off the progression if p+q ≤ m. -/
theorem period_gap (hp : Least f m p) (h : Off f m p q) : m < p+q := by
  have hpq := h.gt hp
  have hpos := hp.pos
  apply Nat.lt_of_not_ge
  intro hb
  have hint : Period f m (q-p) := by
    refine ⟨by omega, ?_⟩
    intro i hi
    by_cases hiq : i+q < m
    · rw [h.per.2 i hiq, hp.per.2 (i+(q-p)) (by omega)]
      congr 1; omega
    · have a := hp.per.2 (i-p) (by omega)
      have b := h.per.2 (i-p) (by omega)
      rw [Nat.sub_add_cancel (by omega : p ≤ i)] at a
      rw [← a, b]
      congr 1; omega
  have d := Nat.dvd_add (h.earlier (q-p) (by omega) hint) (Nat.dvd_refl p)
  rw [Nat.sub_add_cancel (by omega : p ≤ q)] at d
  exact h.outside d

theorem all_divide_of_pure {r : Nat} (hr : Least f m r) (hrm : r ∣ m)
    (hu : ∀ j, 0 < j → j < r → ¬ Period f r j)
    {j : Nat} (hj : Period f m j) : r ∣ j := by
  suffices ∀ l t, l+t = m → Period f m t → r ∣ t from
    this (m-j) j (by have := hj.1; omega) hj
  intro l
  induction l using Nat.strongRecOn with
  | ind l ih =>
    intro t hlt ht
    have hpos := hr.pos
    by_cases h : t+r ≤ m
    · have hh := ih (l-r) (by omega) (t+r) (by omega) (per_add ht hr.per h)
      exact (Nat.dvd_add_iff_left (Nat.dvd_refl r)).mpr hh
    by_cases he : t = m
    · exact he.symm ▸ hrm
    have hrle := hr.per.1
    have hm := per_multiple hr (Nat.dvd_sub hrm (Nat.dvd_refl r)) (by omega)
    exfalso
    apply hu (t+r-m) (by omega) (by omega)
    refine ⟨by omega, ?_⟩
    intro i hi
    rw [ht.2 i (by omega), hm.2 (i+(t+r-m)) (by omega)]
    congr 1; omega

/-- Lemma 3, first assertion. The root is a period dividing m, and
the absence of shorter periods for its prefix means it is unbordered. -/
theorem pure_iff (hp : Least f m p) :
    Pure f m ↔ ∀ j, Period f m j → p ∣ j := by
  have hp0 := hp.pos
  have hpm := hp.per.1
  constructor
  · rintro ⟨r, hr0, hrm, hr, hu⟩
    have hl : Least f m r := by
      refine ⟨hr0, hr, ?_⟩
      intro j hj0 hj
      apply Nat.le_of_not_gt
      intro hjr
      apply hu j hj0 hjr
      exact ⟨by omega, fun i hi => hj.2 i (by have := hr.1; omega)⟩
    have hre : r = p := Nat.le_antisymm (hl.least p hp0 hp.per) (hp.least r hr0 hr)
    subst r
    intro j hj
    exact all_divide_of_pure hl hrm hu hj
  · intro hall
    have hpmul := hall m (per_full _ _)
    refine ⟨p, hp0, hpmul, hp.per, ?_⟩
    intro j hj0 hjp hj
    have hprev := per_multiple hp (Nat.dvd_sub hpmul (Nat.dvd_refl p)) (by omega)
    have hnew : Period f m (j+(m-p)) := by
      refine ⟨by omega, ?_⟩
      intro i hi
      rw [hj.2 i (by omega), ← Nat.add_assoc]
      exact hprev.2 _ (by omega)
    have hd := (Nat.dvd_add_iff_left (Nat.dvd_sub hpmul (Nat.dvd_refl p))).mpr
      (hall _ hnew)
    have := Nat.le_of_dvd hj0 hd
    omega

/-- Signed product on the last j letters. It is used only when j ≤ m. -/
def suffix (f : Nat → Bool) (m : Nat) : Nat → Int
  | 0 => 1
  | j+1 => suffix f m j * (if f (m-(j+1)) then -1 else 1)

/-- The coefficient of z^j in the overlap denominator D, extended by zero. -/
noncomputable def coeff (f : Nat → Bool) (m j : Nat) : Int := by
  classical
  exact if Period f m j then suffix f m j else 0

theorem suffix_unit (f : Nat → Bool) (m j : Nat) :
    (suffix f m j).natAbs = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [suffix, Int.natAbs_mul, ih]
    split <;> decide

theorem coeff_present {j : Nat} (hj : Period f m j) :
    coeff f m j = suffix f m j := by simp [coeff, hj]

theorem coeff_missing {j : Nat} (hj : ¬ Period f m j) :
    coeff f m j = 0 := by simp [coeff, hj]

theorem coeff_unit {j : Nat} (hj : Period f m j) :
    (coeff f m j).natAbs = 1 := by rw [coeff_present hj, suffix_unit]

theorem coeff_bound (f : Nat → Bool) (m j : Nat) :
    (coeff f m j).natAbs ≤ 1 := by
  by_cases h : Period f m j
  · rw [coeff_unit h]; decide
  rw [coeff_missing h]; decide

theorem suffix_step (hp : Period f m p) (j : Nat) (hj : j+p ≤ m) :
    suffix f m (j+p) = suffix f m p * suffix f m j := by
  induction j with
  | zero => simp [suffix]
  | succ j ih =>
    have h := hp.2 (m-(j+p+1)) (by omega)
    rw [show m-(j+p+1)+p = m-(j+1) by omega] at h
    rw [show j.succ+p=j+p+1 by omega, suffix, suffix,
        ih (by omega), h, Int.mul_assoc]

theorem coeff_step (hp : Least f m p) {n : Nat}
    (hn : 0 < n) (hm : n ≤ m) (hd : p ∣ n) :
    coeff f m n = coeff f m (n-p) * coeff f m p := by
  have hle := Nat.le_of_dvd hn hd
  have he := suffix_step hp.per (n-p) (by omega)
  rw [Nat.sub_add_cancel hle] at he
  rw [coeff_present (per_multiple hp hd hm),
      coeff_present (per_multiple hp (Nat.dvd_sub hd (Nat.dvd_refl p)) (by omega)),
      coeff_present hp.per, he, Int.mul_comm]

/-- Finite sum over 0 ≤ i < n. -/
def total (w : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total w n + w n

theorem total_congr {a b : Nat → Int} (n : Nat)
    (h : ∀ i, i < n → a i = b i) : total a n = total b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem total_add (a b : Nat → Int) (n : Nat) :
    total (fun i => a i + b i) n = total a n + total b n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

def atom (i : Nat) (v : Int) (j : Nat) : Int := if j = i then v else 0

theorem total_atom (i n : Nat) (v : Int) :
    total (atom i v) n = if i < n then v else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih, atom]
    split <;> split <;> split <;> omega

/-- Coefficientwise relation D(z) g(z) = 1 for D with constant term 1.
At positive n the term s(0)g(n) is written separately. -/
structure Inverse (s g : Nat → Int) : Prop where
  init : g 0 = 1
  row : ∀ n, 0 < n → g n + total (fun i => s (n-i) * g i) n = 0

variable {s g : Nat → Int}

theorem sparse_row (h : Inverse s g) (hp : 0 < p) (hpq : p < q)
    {n : Nat} (hn : 0 < n)
    (gp : p < n → g p = -s p) (gq : q < n → g q = -s q)
    (rest : ∀ i, i < n → i ≠ 0 → i ≠ p → i ≠ q → s (n-i)*g i = 0) :
    g n = -s n + (if p < n then s (n-p)*s p else 0) +
                  (if q < n then s (n-q)*s q else 0) := by
  have e : total (fun i => s (n-i) * g i) n =
      total (fun i => (atom 0 (s n) i + atom p (-(s (n-p)*s p)) i) +
        atom q (-(s (n-q)*s q)) i) n := by
    apply total_congr
    intro i hi
    by_cases hi0 : i = 0
    · subst i
      simp [atom, h.init, show 0 ≠ p by omega, show 0 ≠ q by omega]
    by_cases hip : i = p
    · subst i
      simp [atom, gp hi, hi0, show p ≠ q by omega, Int.mul_neg]
    by_cases hiq : i = q
    · subst i
      simp [atom, gq hi, hi0, hip, Int.mul_neg]
    simp [atom, rest i hi hi0 hip hiq, hi0, hip, hiq]
  rw [total_add, total_add, total_atom, total_atom, total_atom, if_pos hn] at e
  have hh := h.row n hn
  rw [e] at hh
  by_cases h1 : p < n <;> by_cases h2 : q < n <;> simp [h1, h2] at hh ⊢ <;> omega

theorem prev_missing (hq : Off f m p q) {n : Nat} (hn : p ≤ n) (hnq : n-p < q)
    (hd : ¬ p ∣ n) : coeff f m (n-p) = 0 := by
  apply coeff_missing
  intro hper
  have hv := Nat.dvd_add (hq.earlier _ hnq hper) (Nat.dvd_refl p)
  rw [Nat.sub_add_cancel hn] at hv
  exact hd hv

/-- Equation (3), with the additional endpoint g_q = -s_q. -/
theorem short_coeff (hp : Least f m p) (hq : Off f m p q)
    (h : Inverse (coeff f m) g) (n : Nat) (hn : n ≤ q) :
    g n = if n = 0 then 1 else if n = p then -coeff f m p
       else if n = q then -coeff f m q else 0 := by
  have hpq := hq.gt hp
  have hp0 := hp.pos
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst n; simp [h.init]
    have eq := sparse_row h hp0 hpq (by omega : 0 < n)
      (fun hpn => by
        rw [ih p hpn (by omega)]
        simp [show p ≠ 0 by omega])
      (fun hqn => by omega)
      (fun i hi hi0 hip hiq => by
        rw [ih i hi (by omega)]
        simp [hi0, hip, hiq])
    rw [if_neg (by omega : ¬ q < n)] at eq
    rw [eq, if_neg hn0, Int.add_zero]
    by_cases hnp : n = p
    · subst n; simp
    rw [if_neg hnp]
    by_cases heq : n = q
    · subst n
      rw [if_pos rfl, if_pos hpq, prev_missing hq (by omega) (by omega) hq.outside]
      simp
    rw [if_neg heq]
    by_cases hd : p ∣ n
    · have hle := Nat.le_of_dvd (by omega : 0 < n) hd
      rw [if_pos (by omega : p < n), coeff_step hp (by omega) (by have := hq.per.1; omega) hd]
      omega
    have hz := coeff_missing (f := f) (m := m) (j := n)
      (fun hper => hd (hq.earlier _ (by omega) hper))
    rw [hz]
    by_cases hpn : p < n
    · rw [if_pos hpn, prev_missing hq (by omega) (by omega) hd]
      simp
    simp [hpn]

/-- Equation (4) and the extra term that enters at n = p+q. -/
theorem middle_coeff (hp : Least f m p) (hq : Off f m p q)
    (h : Inverse (coeff f m) g) (n : Nat) (hn : q ≤ n) (ht : n ≤ p+q) :
    g n = -coeff f m n + coeff f m (n-p)*coeff f m p +
      (if n = p+q then coeff f m p*coeff f m q else 0) := by
  have hpq := hq.gt hp
  have hp0 := hp.pos
  have eq := sparse_row h hp0 hpq (by omega : 0 < n)
    (fun _ => by
      rw [short_coeff hp hq h p (by omega)]
      simp [show p ≠ 0 by omega])
    (fun _ => by
      rw [short_coeff hp hq h q (by omega)]
      simp [show q ≠ 0 by omega, show q ≠ p by omega])
    (fun i hi hi0 hip hiq => by
      by_cases hl : i ≤ q
      · rw [short_coeff hp hq h i hl]
        simp [hi0, hip, hiq]
      have hz : ¬ Period f m (n-i) := fun hper => by
        have := hp.least _ (by omega) hper
        omega
      rw [coeff_missing hz, Int.zero_mul])
  rw [eq, if_pos (by omega : p < n)]
  by_cases he : n = p+q
  · rw [if_pos he, if_pos (by omega : q < n), show n-q=p by omega]
  rw [if_neg he]
  by_cases heq : q < n
  · have hz : ¬ Period f m (n-q) := fun hper => by
      have := hp.least _ (by omega) hper
      omega
    rw [if_pos heq, coeff_missing hz, Int.zero_mul]
  rw [if_neg heq]

/-- The first exceptional inverse coefficient is at p+q. This theorem
proves the formula, its absolute value, and the strict firstness assertion. -/
theorem first_inverse (hp : Least f m p) (hq : Off f m p q)
    (h : Inverse (coeff f m) g) :
    (∀ n, n < p+q → (g n).natAbs ≤ 1) ∧
    g (p+q) = 2*(coeff f m p * coeff f m q) ∧ (g (p+q)).natAbs = 2 := by
  have hpq := hq.gt hp
  have hp0 := hp.pos
  constructor
  · intro n hn
    by_cases hshort : n < q
    · rw [short_coeff hp hq h n (by omega)]
      split
      · decide
      split
      · rw [Int.natAbs_neg, coeff_unit hp.per]; decide
      split
      · rw [Int.natAbs_neg, coeff_unit hq.per]; decide
      decide
    rw [middle_coeff hp hq h n (by omega) (by omega), if_neg (by omega : n ≠ p+q),
        Int.add_zero]
    by_cases hm : n ≤ m
    · by_cases hd : p ∣ n
      · rw [coeff_step hp (by omega) hm hd]; omega
      rw [prev_missing hq (by omega) (by omega) hd, Int.zero_mul, Int.add_zero,
          Int.natAbs_neg]
      exact coeff_bound _ _ _
    rw [coeff_missing (fun hper => hm hper.1), Int.neg_zero, Int.zero_add,
        Int.natAbs_mul, coeff_unit hp.per, Nat.mul_one]
    exact coeff_bound _ _ _
  have hz : ¬ Period f m (p+q) := fun he => Nat.not_le_of_lt (period_gap hp hq) he.1
  have he : g (p+q) = 2*(coeff f m p * coeff f m q) := by
    rw [middle_coeff hp hq h _ (by omega) (by omega), if_pos rfl,
        coeff_missing hz, Nat.add_sub_cancel_left, Int.mul_comm (coeff f m q)]
    omega
  refine ⟨he, ?_⟩
  rw [he, Int.natAbs_mul, Int.natAbs_mul, coeff_unit hp.per, coeff_unit hq.per]
  decide

/-- The binary specialization of the counting-series identity (2).
This intermediate interface is discharged by partitions_identity and word_partitions. -/
structure CountIdentity (f : Nat → Bool) (m : Nat) (A g : Nat → Int) : Prop where
  inverse : Inverse (coeff f m) g
  empty : A 0 = 1
  before : ∀ d, 0 < d → d < m → A d = 0
  after : ∀ n, A (m+n) = -(coeff f m m)*g n

/-- Theorem 1, exceptional case, and the upper bound of Corollary 2.
The hypotheses are the least and first exceptional periods of a concrete
word, together with the coefficient identity of Lemma 4. -/
theorem first_imbalance {A : Nat → Int} (hp : Least f m p) (hq : Off f m p q)
    (h : CountIdentity f m A g) :
    ¬ Pure f m ∧ m+p+q ≤ 3*m-1 ∧
    (∀ d, d < m+p+q → (A d).natAbs ≤ 1) ∧ (A (m+p+q)).natAbs = 2 := by
  obtain ⟨hbound, _, hexact⟩ := first_inverse hp hq h.inverse
  refine ⟨fun hroot => hq.outside ((pure_iff hp).mp hroot q hq.per), ?_, ?_, ?_⟩
  · have := hq.gt hp
    have := hq.per.1
    omega
  · intro d hd
    by_cases he : d = 0
    · rw [he, h.empty]; decide
    by_cases hsmall : d < m
    · rw [h.before _ (by omega) hsmall]; decide
    rw [show d=m+(d-m) by omega, h.after, Int.natAbs_mul, Int.natAbs_neg,
        coeff_unit (per_full f m), Nat.one_mul]
    exact hbound _ (by omega)
  rw [Nat.add_assoc, h.after, Int.natAbs_mul, Int.natAbs_neg, coeff_unit (per_full f m),
      Nat.one_mul, hexact]

theorem total_truncate {w : Nat → Int} {a b : Nat} (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i < b → w i = 0) : total w b = total w a := by
  induction b with
  | zero => rw [show a = 0 by omega]
  | succ b ih =>
    by_cases he : a = b+1
    · rw [he]
    rw [total, h b (by omega) (by omega), Int.add_zero]
    exact ih (by omega) (fun i hi hi' => h i hi (by omega))

theorem total_mul (a : Int) (w : Nat → Int) (n : Nat) :
    total (fun i => a * w i) n = a * total w n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, total, ih, Int.mul_add]

theorem Inverse.full (h : Inverse s g) (hs : s 0 = 1) (n : Nat) :
    total (fun i => s (n-i)*g i) (n+1) = if n = 0 then 1 else 0 := by
  rw [total, Nat.sub_self, hs, Int.one_mul]
  by_cases hn : n = 0
  · subst n; simp [total, h.init]
  rw [if_neg hn, Int.add_comm]
  exact h.row _ (by omega)

/-- The coefficient version of the finite geometric sum for D when all
periods are multiples of p. Only the endpoint j = m needs a correction. -/
theorem geometric_step (hp : Least f m p) (hroot : Pure f m) (j : Nat) :
    coeff f m (j+p) + (if j = m then coeff f m p * coeff f m m else 0) =
    coeff f m p * coeff f m j := by
  have hall := (pure_iff hp).mp hroot
  have hp0 := hp.pos
  by_cases he : j = m
  · subst j
    have hz : ¬ Period f m (m+p) := fun h => by have := h.1; omega
    rw [if_pos rfl, coeff_missing hz, Int.zero_add]
  rw [if_neg he, Int.add_zero]
  by_cases hm : j < m
  · by_cases hd : p ∣ j
    · have hdiff := Nat.dvd_sub (hall _ (per_full f m)) hd
      have hle := Nat.le_of_dvd (by omega : 0 < m-j) hdiff
      rw [coeff_step hp (by omega) (by omega) (Nat.dvd_add hd (Nat.dvd_refl p)),
          Nat.add_sub_cancel, Int.mul_comm]
    have hz : ¬ Period f m j := fun h => hd (hall _ h)
    have hz' : ¬ Period f m (j+p) :=
      fun h => hd ((Nat.dvd_add_iff_left (Nat.dvd_refl p)).mpr (hall _ h))
    rw [coeff_missing hz', coeff_missing hz, Int.mul_zero]
  have hz : ¬ Period f m j := fun h => by have := h.1; omega
  have hz' : ¬ Period f m (j+p) := fun h => by have := h.1; omega
  rw [coeff_missing hz', coeff_missing hz, Int.mul_zero]

theorem geometric_row (hp : Least f m p) (hroot : Pure f m)
    (h : Inverse (coeff f m) g) (n : Nat) (hn : p ≤ n) :
    g n = (if m ≤ n-p then coeff f m p * coeff f m m * g (n-p-m) else 0)
       - coeff f m p * (if n-p = 0 then 1 else 0) := by
  have hp0 := hp.pos
  let w := fun i => coeff f m (n-i)*g i
  let c := coeff f m p * coeff f m m * g (n-p-m)
  let v := fun i => if m ≤ n-p then atom (n-p-m) c i else 0
  have hv : total v (n-p+1) = if m ≤ n-p then c else 0 := by
    by_cases hle : m ≤ n-p
    · simp only [v, if_pos hle]
      rw [total_atom, if_pos (by omega)]
    simp only [v, if_neg hle]
    have he : ∀ b, total (fun _ => 0) b = 0 := by
      intro b
      induction b with
      | zero => rfl
      | succ b ih => rw [total, ih]; rfl
    exact he _
  have hw : total w n = total w (n-p+1) := by
    apply total_truncate (by omega)
    intro i hi hi'
    have hz : ¬ Period f m (n-i) := fun he => by
      have := hp.least _ (by omega) he
      omega
    simp [w, coeff_missing hz]
  have he : total (fun i => w i + v i) (n-p+1) =
      total (fun i => coeff f m p * (coeff f m (n-p-i)*g i)) (n-p+1) := by
    apply total_congr
    intro i hi
    have ht := congrArg (fun a => a*g i) (geometric_step hp hroot (n-p-i))
    dsimp only at ht
    rw [Int.add_mul, Int.mul_assoc (coeff f m p) (coeff f m (n-p-i)),
        show n-p-i+p = n-i by omega] at ht
    change coeff f m (n-i) * g i + v i = _
    rw [← ht]
    congr 1
    by_cases hd : n-p-i=m
    · rw [if_pos hd]
      have hle : m ≤ n-p := by omega
      have hi' : n-p-m=i := by omega
      simp only [v, c, atom, if_pos hle, hi', if_pos rfl]
    rw [if_neg hd, Int.zero_mul]
    simp only [v, atom]
    split
    · rw [if_neg (by omega)]
    rfl
  rw [total_add, ← hw, hv, total_mul, h.full (by rw [coeff_present (per_zero f m)]; rfl)] at he
  have hh := h.row n (by omega)
  change g n + total w n = 0 at hh
  dsimp only [c] at he
  omega

/-- Section 4, geometric branch. Every inverse coefficient has absolute
value at most one, without any truncation bound on n. -/
theorem bounded_inverse (hp : Least f m p) (hroot : Pure f m)
    (h : Inverse (coeff f m) g) (n : Nat) : (g n).natAbs ≤ 1 := by
  have hp0 := hp.pos
  have hpm := hp.per.1
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · rw [hn, h.init]; decide
    by_cases hsmall : n < p
    · have hz : total (fun i => coeff f m (n-i)*g i) n = 0 := by
        have hh := total_truncate (w := fun i => coeff f m (n-i)*g i)
          (Nat.zero_le n) (fun i _ hi => by
            have hnper : ¬ Period f m (n-i) := fun hper => by
              have := hp.least _ (by omega) hper
              omega
            simp only [coeff_missing hnper, Int.zero_mul])
        exact hh
      have := h.row n (by omega)
      rw [hz, Int.add_zero] at this
      rw [this]; decide
    rw [geometric_row hp hroot h n (by omega)]
    by_cases hle : m ≤ n-p
    · rw [if_pos hle, if_neg (by omega : n-p ≠ 0), Int.mul_zero, Int.sub_zero,
          Int.natAbs_mul, Int.natAbs_mul, coeff_unit hp.per,
          coeff_unit (per_full f m), Nat.one_mul]
      exact ih _ (by omega)
    rw [if_neg hle, Int.zero_sub, Int.natAbs_neg, Int.natAbs_mul, coeff_unit hp.per,
        Nat.one_mul]
    split <;> decide

theorem first_witness (R : Nat → Prop) {n : Nat} (h : R n) :
    ∃ j, R j ∧ ∀ i, i < j → ¬ R i := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : ∃ i, i < n ∧ R i
    · obtain ⟨i, hi, hr⟩ := hp
      exact ih i hi hr
    exact ⟨n, h, fun i hi hr => hp ⟨i, hi, hr⟩⟩

theorem least_exists (f : Nat → Bool) {m : Nat} (hm : 0 < m) : ∃ p, Least f m p := by
  obtain ⟨p, ⟨hp, hp'⟩, hmin⟩ := first_witness (fun j => 0 < j ∧ Period f m j)
    ⟨hm, per_full f m⟩
  exact ⟨p, hp, hp', fun j hj hj' => Nat.le_of_not_gt (fun h => hmin j h ⟨hj, hj'⟩)⟩

theorem off_exists (hp : Least f m p) (hn : ¬ Pure f m) : ∃ q, Off f m p q := by
  classical
  have hbad : ∃ j, Period f m j ∧ ¬ p ∣ j := by
    apply Classical.byContradiction
    intro h
    apply hn
    apply (pure_iff hp).mpr
    intro i hi
    exact Classical.byContradiction fun hd => h ⟨i, hi, hd⟩
  obtain ⟨j, hj⟩ := hbad
  obtain ⟨q, ⟨hq, hnd⟩, hmin⟩ := first_witness (fun i => Period f m i ∧ ¬ p ∣ i) hj
  exact ⟨q, hq, hnd, fun i hi hp' =>
    Classical.byContradiction fun hd => hmin i hi ⟨hp', hd⟩⟩

/-- Conditional form of Theorem 1 and the sufficiency of the sharp
test range. For every nonempty binary pattern, assuming Lemma 4's
coefficient relation, checking through 3m−1 is equivalent to bounded
imbalance at every length and to being a power of an unbordered word. -/
theorem parity_criterion {A : Nat → Int} (hm : 0 < m) (h : CountIdentity f m A g) :
    (Pure f m ↔ ∀ d, (A d).natAbs ≤ 1) ∧
    (Pure f m ↔ ∀ d, d ≤ 3*m-1 → (A d).natAbs ≤ 1) := by
  obtain ⟨p, hp⟩ := least_exists f hm
  have forward : Pure f m → ∀ d, (A d).natAbs ≤ 1 := by
    intro hr d
    by_cases he : d = 0
    · rw [he, h.empty]; decide
    by_cases hsmall : d < m
    · rw [h.before _ (by omega) hsmall]; decide
    rw [show d=m+(d-m) by omega, h.after, Int.natAbs_mul, Int.natAbs_neg,
        coeff_unit (per_full f m), Nat.one_mul]
    exact bounded_inverse hp hr h.inverse _
  have reverse : (∀ d, d ≤ 3*m-1 → (A d).natAbs ≤ 1) → Pure f m := by
    intro htest
    apply Classical.byContradiction
    intro hn
    obtain ⟨q, hq⟩ := off_exists hp hn
    obtain ⟨_, hbound, _, hfail⟩ := first_imbalance hp hq h
    have := htest _ hbound
    omega
  exact ⟨⟨forward, fun hall => reverse (fun d _ => hall d)⟩,
    ⟨fun hr d _ => forward hr d, reverse⟩⟩

/-- The first m bits are 0, then m−2 ones, then 0. -/
def extremal (m i : Nat) : Bool := decide (0 < i ∧ i+1 < m)

/-- For m ≥ 3 the only positive periods are m−1 and m. -/
theorem extremal_periods {m : Nat} (hm : 3 ≤ m) :
    Least (extremal m) m (m-1) ∧ Off (extremal m) m (m-1) m := by
  have hsmall : ∀ j, 0 < j → Period (extremal m) m j → m-1 ≤ j := by
    intro j hj hper
    apply Nat.le_of_not_gt
    intro he
    have hbad := hper.2 0 (by omega)
    simp [extremal, hj, show j+1 < m by omega] at hbad
  have hper : Period (extremal m) m (m-1) := by
    refine ⟨by omega, ?_⟩
    intro i hi
    rw [show i=0 by omega]
    simp [extremal, show ¬ (m-1+1 < m) by omega]
  refine ⟨⟨by omega, hper, hsmall⟩, ⟨per_full _ _, ?_, ?_⟩⟩
  · intro hd
    have hd1 := Nat.dvd_sub hd (Nat.dvd_refl (m-1))
    have := Nat.le_of_dvd (by omega : 0 < m-(m-1)) hd1
    omega
  intro j hj hper'
  by_cases he : j = 0
  · simp [he]
  have hle := hsmall j (by omega) hper'
  rw [show j=m-1 by omega]
  exact Nat.dvd_refl _

/-- Corollary 2, sharpness, under the same counting identity. -/
theorem sharp_test {A : Nat → Int} (hm : 3 ≤ m) (h : CountIdentity (extremal m) m A g) :
    (∀ d, d < 3*m-1 → (A d).natAbs ≤ 1) ∧ (A (3*m-1)).natAbs = 2 := by
  obtain ⟨hp, hq⟩ := extremal_periods hm
  obtain ⟨_, _, hall, hfail⟩ := first_imbalance hp hq h
  rw [show 3*m-1 = m+(m-1)+m by omega]
  exact ⟨hall, hfail⟩


/-- Numerical content of the two first-occurrence partitions in Section 3.
A counts avoiding words with signs, H counts words whose first hit ends
at their last letter. The range i=0,...,n parametrizes a first hit at
length m+i, leaving j=n-i of the appended letters unused. We take these
partition identities as intermediate hypotheses, proved below in word_partitions. -/
structure Partitions (f : Nat → Bool) (m : Nat) (A H : Nat → Int) : Prop where
  early : ∀ t, t < m → H t = 0
  letter : ∀ n, A n + H n = if n = 0 then 1 else 0
  pattern : ∀ n, coeff f m m * A n = total (fun i =>
      if n-i < m then coeff f m (n-i) * H (m+i) else 0) (n+1)

theorem coeff_square (f : Nat → Bool) (m : Nat) :
    coeff f m m * coeff f m m = 1 := by
  have h := (Int.natAbs_eq_iff.mp (coeff_unit (per_full f m)))
  rcases h with h|h <;> rw [h] <;> decide

/-- Coefficientwise proof of the algebra in Lemma 4. Adding the missing
term at shift m combines the two first-occurrence partitions. -/
theorem combine_partitions {A H : Nat → Int} (h : Partitions f m A H)
    (n : Nat) :
    total (fun i => coeff f m (n-i) * H (m+i)) (n+1) =
       coeff f m m * (A n + H n) := by
  let w := fun i => if n-i < m then coeff f m (n-i)*H (m+i) else 0
  let v := atom (n-m) (coeff f m m * H n)
  have hv : total v (n+1) = coeff f m m * H n := by
    unfold v
    rw [total_atom, if_pos (by omega)]
  have e : total (fun i => coeff f m (n-i) * H (m+i)) (n+1) =
      total (fun i => w i + v i) (n+1) := by
    apply total_congr
    intro i hi
    by_cases ht : n < m
    · simp [v, atom, w, h.early n ht, show n-i < m by omega]
    by_cases he : n-i=m
    · have hi' : i = n-m := by omega
      simp only [v, atom, w, he, show m+i=n by omega, if_pos hi',
        if_neg (Nat.lt_irrefl m), Int.zero_add]
    have hi' : i ≠ n-m := by omega
    simp only [v, atom, w, if_neg hi', Int.add_zero]
    split
    · rfl
    · have hz : ¬ Period f m (n-i) := fun hh => by have := hh.1; omega
      rw [coeff_missing hz, Int.zero_mul]
  have hw : total w (n+1) = coeff f m m * A n := (h.pattern n).symm
  rw [e, total_add, hw, hv, Int.mul_add]

theorem partitions_identity {A H : Nat → Int} (hm : 0 < m)
    (h : Partitions f m A H) :
    CountIdentity f m A (fun n => coeff f m m * H (m+n)) := by
  have hfull : ∀ n, total (fun i => coeff f m (n-i)*(coeff f m m * H (m+i))) (n+1)
      = if n=0 then 1 else 0 := by
    intro n
    have he := total_congr (a := fun i => coeff f m (n-i)*(coeff f m m * H (m+i)))
      (b := fun i => coeff f m m * (coeff f m (n-i)*H (m+i))) (n+1)
      (fun i _ => by
        dsimp only
        rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (coeff f m (n-i))])
    rw [he, total_mul, combine_partitions h, ← Int.mul_assoc, coeff_square, Int.one_mul,
        h.letter]
  have hs : coeff f m 0 = 1 := by rw [coeff_present (per_zero f m)]; rfl
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have e := hfull 0
    simpa [total, hs] using e
  · intro n hn
    have e := hfull n
    rw [total, Nat.sub_self, hs, Int.one_mul, Int.add_comm,
        if_neg (by omega : n ≠ 0)] at e
    exact e
  · have e := h.letter 0
    rw [h.early _ hm] at e
    omega
  · intro d hd he
    have e := h.letter d
    rw [h.early _ he, if_neg (by omega : d ≠ 0)] at e
    omega
  · intro n
    have e := h.letter (m+n)
    rw [if_neg (by omega : m+n ≠ 0)] at e
    rw [Int.neg_mul, ← Int.mul_assoc, coeff_square, Int.one_mul]
    omega

/-- Under just the two signed counting partitions and absence of early
hits, the assertion of Conjecture 5 and its converse follow for every
nonempty word. The coefficient identity need not be assumed separately. -/
theorem partition_criterion {A H : Nat → Int} (hm : 0 < m)
    (h : Partitions f m A H) :
    (Pure f m ↔ ∀ d, (A d).natAbs ≤ 1) ∧
    (Pure f m ↔ ∀ d, d ≤ 3*m-1 → (A d).natAbs ≤ 1) :=
  parity_criterion hm (partitions_identity hm h)

abbrev Word := Nat → Bool
def put (x : Word) (i : Nat) (b : Bool) : Word := fun j => if j=i then b else x j
/-- Signed sum on all d-bit words. Choosing 0 adds the contribution and
choosing 1 subtracts it, giving exactly the sign (−1)^(number of ones). -/
def mass : Nat → (Word → Int) → Int
  | 0, V => V (fun _ => false)
  | d+1, V => mass d (fun x => V (put x d false) - V (put x d true))

noncomputable def mark (P : Prop) : Int := by
  classical
  exact if P then 1 else 0

theorem mass_zero (d : Nat) : mass d (fun _ => 0) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [mass, ih]

theorem mass_add (d : Nat) (F G : Word → Int) :
    mass d (fun x => F x + G x) = mass d F + mass d G := by
  induction d generalizing F G with
  | zero => rfl
  | succ d ih =>
    rw [mass, mass, mass, ← ih]
    congr 1; funext x; omega

theorem mass_mul (d : Nat) (c : Int) (F : Word → Int) :
    mass d (fun x => c * F x) = c * mass d F := by
  induction d generalizing F with
  | zero => rfl
  | succ d ih => simp only [mass, ← Int.mul_sub, ih]

theorem mass_total (d n : Nat) (V : Nat → Word → Int) :
    mass d (fun x => total (fun i => V i x) n) = total (fun i => mass d (V i)) n := by
  induction n with
  | zero => simp [total, mass_zero]
  | succ n ih => simp only [total, mass_add, ih]

def LocalAt (R : Word → Prop) (d : Nat) :=
  ∀ x y : Word, (∀ i, i < d → x i = y i) → (R x ↔ R y)

def Hit (f : Word) (m i : Nat) (x : Word) := ∀ t, t < m → x (i+t) = f t
def Earlier (f : Word) (m i : Nat) (x : Word) := ∀ j, j < i → ¬ Hit f m j x
def First (f : Word) (m i : Nat) (x : Word) := Earlier f m i x ∧ Hit f m i x
def Avoid (f : Word) (m d : Nat) (x : Word) := ∀ j, j+m ≤ d → ¬ Hit f m j x

theorem hit_local {d i : Nat} (h : i+m ≤ d) : LocalAt (Hit f m i) d := by
  intro x y hxy
  unfold Hit
  constructor <;> intro hh t ht
  · rw [← hxy _ (by omega)]; exact hh t ht
  · rw [hxy _ (by omega)]; exact hh t ht

theorem avoid_local (f : Word) (m d : Nat) : LocalAt (Avoid f m d) d := by
  intro x y hxy
  constructor <;> intro ha j hj hh
  · exact ha j hj ((hit_local hj x y hxy).mpr hh)
  · exact ha j hj ((hit_local hj x y hxy).mp hh)

theorem first_local (f : Word) (m i : Nat) : LocalAt (First f m i) (i+m) := by
  intro x y hxy
  unfold First
  apply and_congr _ (hit_local (Nat.le_refl _) x y hxy)
  constructor <;> intro ha j hj hh
  · exact ha j hj ((hit_local (by omega : j+m ≤ i+m) x y hxy).mpr hh)
  · exact ha j hj ((hit_local (by omega : j+m ≤ i+m) x y hxy).mp hh)

def Tail (f : Word) (m a j : Nat) (x : Word) :=
  ∀ t, t < j → x (a+t) = f (m-j+t)

theorem peel_tail (f : Word) {R : Word → Prop} {a j m : Nat}
    (hr : LocalAt R a) (hj : j ≤ m) :
    mass (a+j) (fun x => mark (R x ∧ Tail f m a j x)) =
      suffix f m j * mass a (fun x => mark (R x)) := by
  induction j generalizing a R with
  | zero =>
    have he : ∀ x, Tail f m a 0 x := fun _ _ ht => by omega
    simp [he, suffix]
  | succ j ih =>
    let R' : Word → Prop := fun x => R x ∧ x a = f (m-(j+1))
    have hloc : LocalAt R' (a+1) := by
      intro x y hxy
      exact and_congr (hr x y (fun i hi => hxy i (by omega))) (by rw [hxy a (by omega)])
    have hsplit : ∀ x, (R x ∧ Tail f m a (j+1) x) ↔ R' x ∧ Tail f m (a+1) j x := by
      intro x
      constructor
      · rintro ⟨hx, ht⟩
        refine ⟨⟨hx, by simpa using ht 0 (by omega)⟩, ?_⟩
        intro t ht'
        rw [show a+1+t=a+(t+1) by omega, ht _ (by omega)]
        congr 1; omega
      rintro ⟨⟨hx, ha⟩, ht⟩
      refine ⟨hx, ?_⟩
      intro t ht'
      cases t with
      | zero => exact ha
      | succ t =>
        rw [show a+t.succ=a+1+t by omega, ht _ (by omega)]
        congr 1; omega
    have hp : mass (a+1) (fun x => mark (R' x)) =
        (if f (m-(j+1)) then -1 else 1) * mass a (fun x => mark (R x)) := by
      rw [mass, ← mass_mul]
      congr 1; funext x
      have eq (b : Bool) : R (put x a b) ↔ R x :=
        hr _ _ (fun i hi => by simp [put, show i ≠ a by omega])
      have ev (b : Bool) : put x a b a = b := by simp [put]
      dsimp only [R']
      simp only [eq, ev]
      cases hv : f (m-(j+1)) <;> by_cases hh : R x <;> simp [mark, hh]
    simp only [hsplit, show a+(j+1)=a+1+j by omega]
    rw [ih hloc (by omega), hp, suffix, Int.mul_assoc]

theorem overlap {i n : Nat} {x : Word} (hin : i ≤ n) (hs : n-i < m)
    (hi : Hit f m i x) :
    Hit f m n x ↔ Period f m (n-i) ∧ Tail f m (i+m) (n-i) x := by
  constructor
  · intro hn
    constructor
    · refine ⟨by omega, ?_⟩
      intro t ht
      rw [← hn t (by omega), ← hi (t+(n-i)) ht]
      congr 1; omega
    intro t ht
    rw [← hn (m-(n-i)+t) (by omega)]
    congr 1; omega
  rintro ⟨hp, ht⟩ t htm
  by_cases he : t+(n-i)<m
  · rw [hp.2 t he, ← hi _ he]
    congr 1; omega
  rw [show n+t=i+m+(t+(n-i)-m) by omega, ht _ (by omega)]
  congr 1; omega

def event (f : Word) (m n i : Nat) (x : Word) :=
  n-i < m ∧ Period f m (n-i) ∧ First f m i x ∧ Tail f m (i+m) (n-i) x

theorem partition_pointwise (f : Word) (m : Nat) (n : Nat) (x : Word) :
    mark (Avoid f m n x ∧ Hit f m n x) =
      total (fun i => mark (event f m n i x)) (n+1) := by
  classical
  have he (i : Nat) (hi : i ≤ n) (hv : event f m n i x) :
      Avoid f m n x ∧ Hit f m n x := by
    rcases hv with ⟨hsmall, hp, hf, ht⟩
    exact ⟨fun j hj => hf.1 j (by omega), (overlap hi hsmall hf.2).mpr ⟨hp, ht⟩⟩
  by_cases hh : Avoid f m n x ∧ Hit f m n x
  · obtain ⟨i, hi, hmin⟩ := first_witness (fun i => Hit f m i x) hh.2
    have hin : i ≤ n := Nat.le_of_not_gt fun h => hmin n h hh.2
    have hs : n-i < m := by
      apply Nat.lt_of_not_ge
      intro h
      exact hh.1 i (by omega) hi
    have hev : event f m n i x := by
      obtain ⟨hp, ht⟩ := (overlap hin hs hi).mp hh.2
      exact ⟨hs, hp, ⟨hmin, hi⟩, ht⟩
    have hsum : total (fun j => mark (event f m n j x)) (n+1) =
        total (atom i 1) (n+1) := by
      apply total_congr
      intro j hj
      by_cases hji : j=i
      · subst j; simp [mark, hev, atom]
      have hnone : ¬ event f m n j x := fun hv => by
        by_cases hlt : j<i
        · exact hmin j hlt hv.2.2.1.2
        exact hv.2.2.1.1 i (by omega) hi
      simp [mark, hnone, atom, hji]
    rw [hsum, total_atom, if_pos (by omega)]
    simp [mark, hh]
  have hsum : total (fun j => mark (event f m n j x)) (n+1) = 0 := by
    apply total_truncate (a := 0) (by omega)
    intro j _ hj
    have hnone : ¬ event f m n j x := fun hv => hh (he j (by omega) hv)
    simp [mark, hnone]
  rw [hsum]
  simp [mark, hh]

/-- Even minus odd count of d-bit words with no consecutive copy of f[0:m]. -/
noncomputable def parity (f : Word) (m d : Nat) :=
  mass d (fun x => mark (Avoid f m d x))

noncomputable def firstMass (f : Word) (m d : Nat) :=
  if m ≤ d then mass d (fun x => mark (First f m (d-m) x)) else 0

theorem event_mass (f : Word) (m n i : Nat) (hi : i ≤ n) :
    mass (n+m) (fun x => mark (event f m n i x)) =
      if n-i < m then coeff f m (n-i)*firstMass f m (m+i) else 0 := by
  classical
  by_cases hs : n-i < m
  · by_cases hp : Period f m (n-i)
    · simp only [event, hs, hp, true_and, if_true, coeff_present hp, firstMass,
        show m ≤ m+i by omega, Nat.add_sub_cancel_left]
      have he := peel_tail f (first_local f m i) (by omega : n-i ≤ m)
      rw [show i+m+(n-i)=n+m by omega, Nat.add_comm i m] at he
      rw [Nat.add_comm i m]
      exact he
    simp [event, hp, mark, mass_zero, coeff_missing hp]
  simp [event, hs, mark, mass_zero]

theorem letter_pointwise (f : Word) (m d : Nat) (x : Word) :
    mark (Avoid f m (d+1) x) +
      (if m ≤ d+1 then mark (First f m (d+1-m) x) else 0) = mark (Avoid f m d x) := by
  classical
  by_cases hle : m ≤ d+1
  · rw [if_pos hle]
    have eq1 : Avoid f m d x ↔ Earlier f m (d+1-m) x := by
      constructor <;> intro ha i hi <;> exact ha i (by omega)
    have eq2 : Avoid f m (d+1) x ↔
        Earlier f m (d+1-m) x ∧ ¬ Hit f m (d+1-m) x := by
      constructor
      · intro ha
        exact ⟨fun i hi => ha i (by omega), ha _ (by omega)⟩
      rintro ⟨he, hh⟩ i hi
      by_cases hi' : i=d+1-m
      · rw [hi']; exact hh
      exact he i (by omega)
    rw [eq1, eq2]
    by_cases ht : Hit f m (d+1-m) x <;> by_cases he : Earlier f m (d+1-m) x <;>
      simp [First, mark, ht, he]
  have ha (n : Nat) (hn : n ≤ d+1) : Avoid f m n x := fun j hj => by omega
  simp [hle, ha _ (Nat.le_refl _), ha d (by omega)]

theorem word_partitions (f : Word) {m : Nat} (hm : 0 < m) :
    Partitions f m (parity f m) (firstMass f m) := by
  constructor
  · intro t ht
    simp [firstMass, show ¬ m ≤ t by omega]
  · intro n
    cases n with
    | zero =>
      have h : Avoid f m 0 (fun _ => false) := fun j hj => by omega
      simp [parity, mass, firstMass, h, mark, show ¬m≤0 by omega]
    | succ d =>
      have he : firstMass f m (d+1) = mass (d+1) (fun x =>
          if m ≤ d+1 then mark (First f m (d+1-m) x) else 0) := by
        by_cases hle : m ≤ d+1 <;> simp [hle, firstMass, mass_zero]
      rw [he]
      unfold parity
      rw [← mass_add]
      simp only [letter_pointwise, Nat.succ_ne_zero, if_false]
      rw [mass]
      have hloc (x : Word) : Avoid f m d (put x d false) ↔ Avoid f m d (put x d true) :=
        avoid_local _ _ _ _ _ (fun i hi => by simp [put, show i ≠ d by omega])
      simp only [hloc, Int.sub_self, mass_zero]
  · intro n
    have he := peel_tail f (avoid_local f m n) (Nat.le_refl m)
    have htail (x : Word) : Tail f m n m x ↔ Hit f m n x := by simp [Tail, Hit]
    simp only [htail, partition_pointwise, mass_total] at he
    rw [coeff_present (per_full _ _)]
    unfold parity
    rw [← he]
    apply total_congr
    intro i hi
    exact event_mass f m n i (by omega)

/-- Binary case of Theorem 1 with no counting hypothesis. -/
theorem binary_criterion (f : Word) {m : Nat} (hm : 0 < m) :
    (Pure f m ↔ ∀ d, (parity f m d).natAbs ≤ 1) ∧
    (Pure f m ↔ ∀ d, d ≤ 3*m-1 → (parity f m d).natAbs ≤ 1) :=
  partition_criterion hm (word_partitions f hm)

/-- The first exceptional length and exact size in Theorem 1. -/
theorem binary_first (hp : Least f m p) (hq : Off f m p q) :
    ¬ Pure f m ∧ m+p+q ≤ 3*m-1 ∧
    (∀ d, d < m+p+q → (parity f m d).natAbs ≤ 1) ∧
    (parity f m (m+p+q)).natAbs = 2 := by
  have hm : 0 < m := Nat.lt_of_lt_of_le hp.pos hp.per.1
  exact first_imbalance hp hq (partitions_identity hm (word_partitions f hm))

/-- The family 0 1^(m−2) 0 attains the sharp bound in Corollary 2. -/
theorem binary_sharp (hm : 3 ≤ m) :
    (∀ d, d < 3*m-1 → (parity (extremal m) m d).natAbs ≤ 1) ∧
    (parity (extremal m) m (3*m-1)).natAbs = 2 := by
  have hm0 : 0 < m := by omega
  exact sharp_test hm (partitions_identity hm0 (word_partitions _ hm0))

end SolvedMath.Parity
