import Std

/-!
# Dilation errors, Section 3

The input is the B-row block formula of Lemma 3 with a Boolean sequence
z. We prove the carry identity, Theorem 1 for small and large multipliers
and the full borderline classification from the bit laws. We derive
the required first two bits from those laws. We do not derive the block formula
from complementarity or prove frequency limits.
-/

namespace SolvedMath.Dilation

def delta (r : Nat) (bit : Bool) : Nat :=
  if r = 0 then 1 else if r = 1 ∧ bit = true then 1 else 2

/-- Formula for the B row in Lemma 3. -/
def B (q : Nat) (z : Nat → Bool) (n : Nat) : Nat :=
  (q+1)*(n/q) + n%q + delta (n%q) (z (n/q))

/-- Addition rather than truncated subtraction records exact differences. -/
def attained (q : Nat) (z : Nat → Bool) (t v : Nat) : Prop :=
  ∃ n, t * B q z n = B q z (t*n) + v

variable {q t r j s : Nat} {z : Nat → Bool}

theorem block (m : Nat) (hr : r < q) :
    B q z (q*m+r) = (q+1)*m + r + delta r (z m) := by
  unfold B
  rw [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hr,
      Nat.mod_eq_of_lt hr]
  simp

/-- Exact carry identity of Section 3 before subtracting any terms. -/
theorem balance (m : Nat) (hr : r < q) (hs : s < q) (h : t*r = q*j+s) :
    t * B q z (q*m+r) + j + delta s (z (t*m+j)) =
    B q z (t*(q*m+r)) + t*delta r (z m) := by
  have step : t*(q*m+r) = q*(t*m+j)+s := by
    rw [Nat.mul_add, Nat.mul_left_comm t q, h, Nat.mul_add]; omega
  rw [step, block m hr, block _ hs, Nat.mul_add, Nat.mul_add,
    Nat.mul_left_comm t (q+1), h, Nat.mul_add (q+1), Nat.succ_mul q j]
  omega

private theorem delta_range (r : Nat) (x : Bool) :
    1 ≤ delta r x ∧ delta r x ≤ 2 := by
  unfold delta; split <;> try split <;> omega
  omega

private theorem high_delta (hr : 2 ≤ r) (x : Bool) : delta r x = 2 := by
  simp [delta,show r ≠ 0 by omega,show r ≠ 1 by omega]

private theorem zero_row (hq : 3 ≤ q) (m t : Nat) :
    t * B q z (q*m+0) + 1 = B q z (t*(q*m+0)) + t := by
  have := balance (z:=z) (t:=t) (j:=0) (s:=0) (r:=0) m (by omega : 0 < q)
    (by omega) (by simp)
  simpa [delta] using this

private theorem one_row (ht : 2 ≤ t) (htq : t ≤ q) (m : Nat) :
    t * B q z (q*m+1) + 2 = B q z (t*(q*m+1)) + t*delta 1 (z m) := by
  by_cases he : t = q
  · have h := balance (z:=z) (t:=t) (j:=1) (s:=0) (r:=1) m (by omega : 1 < q)
      (by omega) (by simp [he])
    rw [show delta 0 (z (t*m+1)) = 1 by rfl] at h
    omega
  · have h := balance (z:=z) (t:=t) (j:=0) (s:=t) (r:=1) m (by omega : 1 < q)
      (by omega) (by simp)
    rw [high_delta ht] at h
    simpa using h

private theorem carry_bound (hr : r < q) (ht : 2 ≤ t)
    (h : t*r = q*j+s) : j < t ∧ (q < t → j+2 ≤ t) := by
  have h₁ := Nat.mul_le_mul_left t hr
  rw [Nat.mul_succ, Nat.mul_comm t q] at h₁
  refine ⟨Nat.lt_of_mul_lt_mul_left (a:=q) (by omega), ?_⟩
  intro hq
  have hh : q*(j+1) < q*t := by rw [Nat.mul_succ]; omega
  exact Nat.lt_of_mul_lt_mul_left hh

private theorem other_rows (hr : r < q) (hl : 2 ≤ r) (ht : 2 ≤ t) (m : Nat) :
    let l := t * B q z (q*m+r)
    let u := B q z (t*(q*m+r))
    u + t ≤ l+1 ∧ l+2 ≤ u+2*t ∧ (q < t → u + t ≤ l) := by
  let j := t*r/q
  let s := t*r%q
  have h : t*r = q*j+s := (Nat.div_add_mod _ _).symm
  have hs : s < q := Nat.mod_lt _ (by omega)
  have hb := balance (z:=z) m hr hs h
  rw [high_delta hl, Nat.mul_comm t 2] at hb
  have hd := delta_range s (z (t*m+j))
  have hj := carry_bound hr ht h
  have hmin : 2 ≤ j + delta s (z (t*m+j)) := by
    have hjnonneg := Nat.zero_le j
    by_cases hj0 : j = 0
    · have hmul := Nat.mul_le_mul_left t hl
      rw [hj0, Nat.mul_zero] at h
      rw [high_delta (show 2 ≤ s by omega)]
      omega
    · omega
  dsimp only
  omega

/-- The common upper and lower bound, with no truncation. -/
theorem small_bounds (hq : 3 ≤ q) (ht : 2 ≤ t) (htq : t ≤ q) (n : Nat) :
    B q z (t*n) + t ≤ t*B q z n + 2 ∧ t*B q z n + 2 ≤ B q z (t*n)+2*t := by
  obtain ⟨m,r,hr,rfl⟩ : ∃ m r, r < q ∧ n = q*m+r :=
    ⟨n/q,n%q,Nat.mod_lt n (by omega),(Nat.div_add_mod n q).symm⟩
  by_cases hr0 : r = 0
  · subst r; have := zero_row (z:=z) hq m t; omega
  by_cases hr1 : r = 1
  · subst r
    have h := one_row (z:=z) ht htq m
    cases hv : z m <;> simp [hv,delta] at h <;> omega
  have := other_rows (z:=z) hr (by omega) ht m
  omega

/-- For the interior entries choose the least r with tr ≥ qj+2.
The edge t=q-1 is handled by r=j+1. -/
private theorem interior_residue (ht : 2 ≤ t) (htq : t < q)
    (hj : 1 ≤ j) (hjt : j+2 ≤ t) :
    ∃ r s, 2 ≤ r ∧ r < q ∧ 2 ≤ s ∧ s < q ∧ t*r = q*j+s := by
  have aux : ∃ r, q*j+2 ≤ t*r ∧ t*r < q*j+q := by
    by_cases close : t+1 = q
    · refine ⟨j+1, ?_⟩
      rw [← close, Nat.mul_succ, Nat.succ_mul t j]
      omega
    · let r := (q*j+1)/t+1
      refine ⟨r, ?_⟩
      have h₁ := Nat.div_add_mod (q*j+1) t
      have h₂ := Nat.mod_lt (q*j+1) (by omega : 0 < t)
      unfold r
      rw [Nat.mul_succ]
      omega
  obtain ⟨r, hlo, hup⟩ := aux
  have hh := Nat.mul_le_mul_left q hj
  rw [Nat.mul_one] at hh
  have hh' := Nat.mul_le_mul_left q (show j+1 ≤ t by omega)
  rw [Nat.mul_succ, Nat.mul_comm q t] at hh'
  exact ⟨r,t*r-q*j,Nat.lt_of_mul_lt_mul_left (a:=t)
    (show t*1 < t*r by rw [Nat.mul_one]; omega),
    Nat.lt_of_mul_lt_mul_left (a:=t) (by omega), by omega, by omega, by omega⟩

private theorem interior_value (ht : 2 ≤ t) (htq : t ≤ q)
    (hj : 1 ≤ j) (hjt : j+2 ≤ t) :
    attained q z t (2*t-2-j) := by
  by_cases he : t = q
  · have h := balance (z:=z) (t:=t) (r:=j+1) (j:=j+1) (s:=0)
      0 (by omega : j+1 < q) (by omega) (by simp [he])
    rw [high_delta (show 2 ≤ j+1 by omega), Nat.mul_comm t 2,
        show delta 0 (z (t*0+(j+1))) = 1 by rfl] at h
    exact ⟨q*0+(j+1), by omega⟩
  · obtain ⟨r,s,hr,hr',hs,hs',h⟩ := interior_residue ht (by omega : t < q) hj hjt
    have hb := balance (z:=z) 0 hr' hs' h
    rw [high_delta hr, high_delta hs, Nat.mul_comm t 2] at hb
    exact ⟨q*0+r,by omega⟩

theorem range_one (v : Nat) : attained q z 1 v ↔ v = 0 := by
  unfold attained
  simp

/-- The entire range for 2 ≤ t ≤ q, including Kimberling's t=k.
The endpoint bits are explicit hypotheses. -/
theorem small_range (hq : 3 ≤ q) (ht : 2 ≤ t) (htq : t ≤ q)
    (hz0 : z 0 = false) (hz1 : z 1 = true) (v : Nat) :
    attained q z t v ↔ t-2 ≤ v ∧ v ≤ 2*t-2 := by
  constructor
  · rintro ⟨n,hn⟩
    have := small_bounds (z:=z) hq ht htq n
    omega
  · rintro ⟨hl,hu⟩
    by_cases h₀ : v = t-2
    · have := one_row (z:=z) ht htq 1
      rw [hz1,show delta 1 true = 1 by rfl,Nat.mul_one t] at this
      exact ⟨q*1+1, by omega⟩
    by_cases h₁ : v = t-1
    · have := zero_row (z:=z) hq 0 t
      exact ⟨q*0+0,by omega⟩
    by_cases h₂ : v = 2*t-2
    · have := one_row (z:=z) ht htq 0
      rw [hz0,show delta 1 false = 2 by rfl,Nat.mul_comm t 2] at this
      exact ⟨q*0+1,by omega⟩
    have := interior_value (z:=z) (j:=2*t-2-v) ht htq (by omega) (by omega)
    rwa [show 2*t-2-(2*t-2-v) = v by omega] at this

/-- At large multipliers the two choices in row 1 fall on opposite
sides of the missing t-2. The inequalities are in addition form. -/
private theorem one_large (hq : 3 ≤ q) (ht : q+2 ≤ t) (m : Nat) :
    let l := t * B q z (q*m+1)
    let u := B q z (t*(q*m+1))
    u ≤ l ∧ (z m = true → l+3 ≤ u+t) ∧ (z m = false → u+t ≤ l) := by
  obtain ⟨j,s,hs,h⟩ : ∃ j s, s < q ∧ t*1 = q*j+s :=
    ⟨t/q,t%q,Nat.mod_lt _ (by omega),by rw [Nat.mul_one,Nat.div_add_mod]⟩
  have hb := balance (z:=z) m (by omega : 1 < q) hs h
  have hj := (carry_bound (by omega : 1 < q) (by omega : 2 ≤ t) h).2 (by omega)
  have hd := delta_range s (z (t*m+j))
  have hmin : 3 ≤ j + delta s (z (t*m+j)) := by
    rw [Nat.mul_one] at h
    by_cases hi : j ≥ 2
    · omega
    · have hj1 : j = 1 := by
        by_cases hz : j = 0
        · rw [hz, Nat.mul_zero] at h; omega
        · omega
      rw [hj1, Nat.mul_one] at h
      rw [high_delta (show 2 ≤ s by omega)]
      omega
  dsimp only
  cases hz : z m <;> rw [hz] at hb
  · rw [show delta 1 false = 2 by rfl, Nat.mul_comm t 2] at hb
    exact ⟨by omega,by intro h'; contradiction,by intros; omega⟩
  · rw [show delta 1 true = 1 by rfl, Nat.mul_one t] at hb
    exact ⟨by omega,by intros; omega,by intro h'; contradiction⟩

theorem large_missing (hq : 3 ≤ q) (ht : q+2 ≤ t) :
    ¬ attained q z t (t-2) := by
  rintro ⟨n,hn⟩
  obtain ⟨m,r,hr,rfl⟩ : ∃ m r, r < q ∧ n = q*m+r :=
    ⟨n/q,n%q,Nat.mod_lt n (by omega),(Nat.div_add_mod n q).symm⟩
  by_cases hr0 : r = 0
  · subst r; have := zero_row (z:=z) hq m t; omega
  by_cases hr1 : r = 1
  · subst r
    obtain ⟨_,hl,hu⟩ := one_large (z:=z) hq ht m
    cases h : z m with
    | true => have := hl h; omega
    | false => have := hu h; omega
  have := (other_rows (z:=z) hr (by omega) (by omega : 2 ≤ t) m).2.2 (by omega)
  omega

/-- An actual missing integer strictly between two attained values. -/
theorem large_gap (hq : 3 ≤ q) (ht : q+2 ≤ t) (hz : z 1 = true) :
    (∃ v, attained q z t v ∧ v < t-2) ∧
    ¬ attained q z t (t-2) ∧ attained q z t (t-1) := by
  have h := zero_row (z:=z) hq 0 t
  refine ⟨?_,large_missing hq ht,⟨q*0+0,by omega⟩⟩
  obtain ⟨h₁,h₂,_⟩ := one_large (z:=z) hq ht 1
  have := h₂ hz
  refine ⟨t*B q z (q*1+1) - B q z (t*(q*1+1)),⟨q*1+1,?_⟩,?_⟩ <;> omega

/-- Row 1 of the table at t=q+1. -/
def pairValue (q : Nat) (u v : Bool) : Nat :=
  if u then (if v then q-1 else q-2)
  else (if v then 2*q else 2*q-1)

theorem border_row (hq : 3 ≤ q) (m : Nat) :
    (q+1)*B q z (q*m+1) = B q z ((q+1)*(q*m+1)) +
      pairValue q (z m) (z ((q+1)*m+1)) := by
  have h := balance (z:=z) (t:=q+1) (r:=1) (s:=1) (j:=1)
    m (by omega : 1 < q) (by omega) (by simp)
  cases h₁ : z m <;> cases h₂ : z ((q+1)*m+1) <;>
    rw [h₁,h₂] at h <;> simp [pairValue,delta] at h ⊢ <;> omega

private theorem border_other (hr : r < q) (hl : 2 ≤ r) (m : Nat) :
    (q+1)*B q z (q*m+r) + r = B q z ((q+1)*(q*m+r)) + 2*q := by
  have := balance (z:=z) (t:=q+1) (j:=r) m hr hr (Nat.succ_mul q r)
  rw [high_delta hl, high_delta hl, Nat.mul_comm (q+1) 2] at this
  omega

/-- Complete support, expressed as an interval plus the table entries. -/
theorem border_support (hq : 3 ≤ q) (v : Nat) :
    attained q z (q+1) v ↔
      (q ≤ v ∧ v ≤ 2*q-2) ∨ ∃ m, v = pairValue q (z m) (z ((q+1)*m+1)) := by
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨m,r,hr,rfl⟩ : ∃ m r, r < q ∧ n = q*m+r :=
      ⟨n/q,n%q,Nat.mod_lt n (by omega),(Nat.div_add_mod n q).symm⟩
    by_cases hr0 : r = 0
    · subst r; have := zero_row (z:=z) hq m (q+1); left; omega
    by_cases hr1 : r = 1
    · subst r
      have := border_row (z:=z) hq m
      exact Or.inr ⟨m, by omega⟩
    have := border_other (z:=z) hr (by omega) m
    left; omega
  · rintro (⟨hl,hu⟩|⟨m,rfl⟩)
    · by_cases he : q = v
      · have := zero_row (z:=z) hq 0 (q+1)
        exact ⟨q*0+0,by omega⟩
      have := border_other (z:=z) (r:=2*q-v) (by omega : 2*q-v < q) (by omega) 0
      exact ⟨q*0+(2*q-v),by omega⟩
    · exact ⟨q*m+1,border_row hq m⟩

theorem border_full (hq : 3 ≤ q)
    (pairs : ∀ u v, ∃ m, z m = u ∧ z ((q+1)*m+1) = v) (v : Nat) :
    attained q z (q+1) v ↔ q-2 ≤ v ∧ v ≤ 2*q := by
  rw [border_support hq]
  constructor
  · rintro (⟨_,_⟩|⟨m,he⟩)
    · omega
    · unfold pairValue at he
      split at he <;> split at he <;> omega
  · intro h
    by_cases mid : q ≤ v ∧ v ≤ 2*q-2
    · exact Or.inl mid
    right
    obtain ⟨m,h₁,h₂⟩ := pairs (decide (v < q)) (decide (v = q-1 ∨ v = 2*q))
    refine ⟨m,?_⟩
    rw [h₁,h₂]
    simp only [pairValue,decide_eq_true_eq]
    split <;> split <;> omega

theorem border_missing (hq : 3 ≤ q)
    (noPair : ∀ m, z m = false → z ((q+1)*m+1) ≠ false) :
    ¬ attained q z (q+1) (2*q-1) := by
  rw [border_support hq]
  rintro (⟨_,_⟩|⟨m,h⟩)
  · omega
  · have := noPair m
    cases hu : z m <;> cases hv : z ((q+1)*m+1) <;>
      simp [hu,hv,pairValue] at h this <;> omega

/-- The only possible zero residues in the bit recursion of Lemma 3. -/
def ZeroRule (q h : Nat) (z : Nat → Bool) : Prop :=
  ∀ m, z m = false → (h*m)%q = 0 ∨ (h*m)%q = 1 ∨ (h*m)%q = q-1

private theorem change_residue (h m : Nat) :
    (h*((q+1)*m+1))%q = ((h*m)%q + h)%q := by
  rw [Nat.mul_add h, Nat.mul_one, Nat.mul_left_comm h, Nat.succ_mul,
      Nat.add_assoc, Nat.mul_add_mod, Nat.mod_add_mod]

/-- Necessity of the restrictions on h in the borderline case. -/
theorem border_obstruction {h : Nat} (hq : 3 ≤ q) (hh : 2*h < q)
    (bad : 3 ≤ h ∨ (h = 2 ∧ q%2 = 0)) (hz : ZeroRule q h z) :
    ¬ attained q z (q+1) (2*q-1) := by
  apply border_missing hq
  intro m hm hm'
  have x := hz m hm
  have y := hz _ hm'
  rw [change_residue] at y
  rcases bad with hb|⟨he,hev⟩
  · rcases x with hx|hx|hx
    · rw [hx, Nat.mod_eq_of_lt (show 0+h < q by omega)] at y
      omega
    · rw [hx, Nat.mod_eq_of_lt (show 1+h < q by omega)] at y
      omega
    · rw [hx, show q-1+h = q*1+(h-1) by omega, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (show h-1 < q by omega)] at y
      omega
  · subst h
    have e : (2*m)%q = 0 := by
      have heq := Nat.div_add_mod (2*m) q
      have hav : q*((2*m)/q) = 2*((q/2)*((2*m)/q)) := by
        rw [← Nat.mul_assoc, show 2*(q/2)=q by omega]
      omega
    rw [e, Nat.mod_eq_of_lt (show 0+2 < q by omega)] at y
    omega

/-- The block bits written without floors. In the third line,
hm=q*i+q-1 implies floor((q-h)m/q)=m-i-1. -/
structure Bits (q h : Nat) (z : Nat → Bool) : Prop where
  zero : ∀ m i, h*m = q*i → z m = false
  first : ∀ m i, h*m = q*i + 1 → z m = !(z i)
  last : ∀ m i, h*m + 1 = q*(i+1) → z m = !(z (m-i-1))
  middle : ∀ m i r, h*m = q*i+r → 2 ≤ r → r+2 ≤ q → z m = true

private theorem cover (q : Nat) (z : Nat → Bool)
    (h0 : z 0 = false) (h1 : z 1 = true)
    (u v w : Nat) (a : z u = false) (b : z ((q+1)*u+1) = false)
    (c : z v = true) (d : z ((q+1)*v+1) = false)
    (e : z w = true) (f : z ((q+1)*w+1) = true) :
    ∀ x y, ∃ m, z m = x ∧ z ((q+1)*m+1) = y := by
  intro x y
  cases x <;> cases y
  · exact ⟨u,a,b⟩
  · exact ⟨0,h0,by simpa using h1⟩
  · exact ⟨v,c,d⟩
  · exact ⟨w,e,f⟩

theorem pairs_one (hq : 3 ≤ q) (R : Bits q 1 z) :
    ∀ x y, ∃ m, z m = x ∧ z ((q+1)*m+1) = y := by
  have h0 := R.zero 0 0 (by simp)
  have h1 : z 1 = true := by rw [R.first 1 0 (by simp),h0]; rfl
  by_cases small : q = 3
  · subst q
    apply cover 3 z h0 h1 2 5 1
    · rw [R.last 2 0 rfl]; exact congrArg Bool.not h1
    · exact R.zero 9 3 rfl
    · rw [R.last 5 1 rfl]; exact congrArg Bool.not (R.zero 3 1 rfl)
    · exact R.zero 21 7 rfl
    · exact h1
    · rw [show (3+1)*1+1=5 by decide,R.last 5 1 rfl]
      exact congrArg Bool.not (R.zero 3 1 rfl)
  let m := q*(q-2)+q-1
  have hm : m+1=q*((q-2)+1) := by unfold m; rw [Nat.mul_succ]; omega
  apply cover q z h0 h1 (q*2) m 1
  · exact R.zero _ 2 (by simp)
  · rw [R.first _ ((q+1)*2) (by rw [Nat.one_mul,Nat.mul_left_comm (q+1)])]
    rw [R.middle _ 2 2 (by simp [Nat.succ_mul]) (by decide) (by omega)]
    rfl
  · rw [R.last m (q-2) (by rw [Nat.one_mul,hm])]
    rw [R.zero _ (q-2) (by rw [Nat.one_mul]; unfold m; omega)]
    rfl
  · exact R.zero _ (m+((q-2)+1)) (by
      rw [Nat.one_mul,Nat.succ_mul,Nat.add_assoc,hm,Nat.mul_add q m])
  · exact h1
  · exact R.middle _ 1 2 (by simp) (by decide) (by omega)

theorem pairs_two (hq : 5 ≤ q) (ho : q%2 = 1) (R : Bits q 2 z) :
    ∀ x y, ∃ m, z m = x ∧ z ((q+1)*m+1) = y := by
  have h0 := R.zero 0 0 (by simp)
  have h1 := R.middle 1 0 2 (by simp) (by decide) (by omega)
  by_cases small : q = 5
  · subst q
    have h7 : z 7 = false := by
      rw [R.last 7 2 rfl]
      exact congrArg Bool.not (R.middle 4 1 3 rfl (by decide) (by decide))
    have h17 : z 17 = true := by
      rw [R.last 17 6 rfl]
      exact congrArg Bool.not (R.zero 10 4 rfl)
    have h13 : z 13 = true := by rw [R.first 13 5 rfl,R.zero 5 2 rfl]; rfl
    have h22 : z 22 = false := by
      rw [R.last 22 8 rfl]
      exact congrArg Bool.not h13
    apply cover 5 z h0 h1 7 1 6 h7
    · exact (R.first 43 17 rfl).trans (congrArg Bool.not h17)
    · exact h1
    · exact h7
    · exact R.middle 6 2 2 rfl (by decide) (by decide)
    · exact (R.last 37 14 rfl).trans (congrArg Bool.not h22)
  let a := q/2+1
  let m := q*a + q/2
  have ha : 2*a = q+1 := by unfold a; omega
  have hm : 2*m+1 = q*(2*a+1) := by
    unfold m
    rw [Nat.mul_succ q (2*a), Nat.mul_left_comm q 2 a]
    omega
  have hm' : 2*m = q*(2*a)+q-1 := by
    rw [Nat.mul_succ] at hm
    omega
  have hu : q*(2*a-2)+q*2 = q*(2*a) := by
    rw [← Nat.mul_add,show 2*a-2+2 = 2*a by omega]
  apply cover q z h0 h1 m (q-1) 1
  · rw [R.last m (2*a) hm]
    rw [R.middle _ (2*a-2) (q-5) (by omega) (by omega) (by omega)]
    rfl
  · have step : 2*((q+1)*m+1) = q*(2*m+2*a+1)+1 := by
      rw [Nat.succ_mul q m, Nat.mul_add 2 (q*m+m) 1, Nat.mul_add 2 (q*m) m,
        Nat.mul_left_comm 2 q m,Nat.mul_succ q (2*m+2*a), Nat.mul_add q (2*m) (2*a)]
      omega
    rw [R.first _ _ step]
    rw [R.middle _ (2*(2*a)+4) 2 (by
      rw [Nat.mul_add q (2*(2*a)) 4, Nat.mul_left_comm q 2 (2*a)]; omega) (by omega) (by omega)]
    rfl
  · exact R.middle _ 1 (q-2) (by rw [Nat.mul_one]; omega) (by omega) (by omega)
  · have aux : (q+1)*(q-1)+1=q*q := by
      rw [Nat.succ_mul q (q-1), Nat.add_assoc, show q-1+1=q by omega]
      have step : q*(q-1)+q*1=q*q := by
        rw [← Nat.mul_add,show q-1+1=q by omega]
      simpa using step
    rw [aux]
    exact R.zero _ (2*q) (Nat.mul_left_comm 2 q q)
  · exact h1
  · exact R.middle _ 2 4 (by simp; omega) (by omega) (by omega)

theorem initial {h : Nat} (hp : 1 ≤ h) (hh : 2*h < q)
    (R : Bits q h z) : z 0 = false ∧ z 1 = true := by
  have h0 := R.zero 0 0 (by simp)
  refine ⟨h0, ?_⟩
  by_cases he : h = 1
  · rw [R.first 1 0 (by simp [he]), h0]; rfl
  exact R.middle 1 0 h (by simp) (by omega) (by omega)

private theorem zero_necessary {h : Nat} (hq : 3 ≤ q)
    (R : Bits q h z) : ZeroRule q h z := by
  intro m hm
  have hr := Nat.mod_lt (h*m) (by omega : 0 < q)
  by_cases h₁ : 2 ≤ (h*m)%q
  · by_cases h₂ : (h*m)%q + 2 ≤ q
    · have := R.middle m (h*m/q) (h*m%q) (Nat.div_add_mod _ _).symm h₁ h₂
      rw [hm] at this
      contradiction
    · omega
  · omega

/-- No integer strictly between two attained differences may be missing. -/
def Interval (q : Nat) (z : Nat → Bool) (t : Nat) : Prop :=
  ∀ a b v, attained q z t a → attained q z t b → a < v → v < b → attained q z t v

theorem border_range {h : Nat} (hq : 3 ≤ q) (hh : 2*h < q)
    (R : Bits q h z) (ok : h = 1 ∨ (h = 2 ∧ q%2 = 1)) (v : Nat) :
    attained q z (q+1) v ↔ q-2 ≤ v ∧ v ≤ 2*q := by
  apply border_full hq
  rcases ok with he|⟨he,ho⟩
  · subst h; exact pairs_one hq R
  · subst h; exact pairs_two (by omega) ho R

/-- Theorem 1 from the block model and bit laws. Here k=q-h, so in
the special case h=2, odd q and odd k mean the same thing. -/
theorem interval_criterion {h : Nat} (hq : 3 ≤ q) (hp : 1 ≤ h) (hh : 2*h < q)
    (R : Bits q h z) (ht : 1 ≤ t) :
    Interval q z t ↔ t ≤ q ∨ (t = q+1 ∧ (h = 1 ∨ (h = 2 ∧ q%2 = 1))) := by
  obtain ⟨h0,h1⟩ := initial hp hh R
  constructor
  · intro hi
    by_cases small : t ≤ q
    · exact Or.inl small
    by_cases big : q+2 ≤ t
    · obtain ⟨⟨v,hv,hl⟩,hmiss,hu⟩ := large_gap hq big h1
      exact False.elim (hmiss (hi v (t-1) (t-2) hv hu hl (by omega)))
    have ht' : t=q+1 := by omega
    subst t
    right
    refine ⟨rfl,?_⟩
    apply Classical.byContradiction
    intro bad
    have hmiss := border_obstruction (h:=h) hq hh (by omega) (zero_necessary hq R)
    have lo : attained q z (q+1) q := (border_support hq _).2 (Or.inl (by omega))
    have up : attained q z (q+1) (2*q) := by
      apply (border_support hq _).2
      right
      exact ⟨0,by simp [pairValue,h0,h1]⟩
    exact hmiss (hi q (2*q) (2*q-1) lo up (by omega) (by omega))
  · intro good a b v ha hb hav hvb
    rcases good with hs|⟨rfl,hb'⟩
    · by_cases one : t = 1
      · subst t
        rw [range_one] at ha hb
        omega
      have h2 : 2 ≤ t := by omega
      rw [small_range hq h2 hs h0 h1] at ha hb ⊢
      omega
    · rw [border_range hq hh R hb'] at ha hb ⊢
      omega

end SolvedMath.Dilation
