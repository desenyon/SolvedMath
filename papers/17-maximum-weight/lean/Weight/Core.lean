module

public import Weight.Upper

@[expose] public section
noncomputable section
namespace Weight
open Filter Topology
open scoped Classical
def count (d n : ℕ) := Fintype.card (Idx (Fin n) d)

/-- Each function realized by a real multilinear polynomial has a realization
by integer coefficients of magnitude at most m, including the constant term. -/
def Suffices (k : Kind) (d n m : ℕ) : Prop :=
  ∀ (f : (Fin n → Bool) → Prop) (p : (Fin n → Bool) → ℝ), p ∈ Poly (Fin n) d →
    Reads k f p → ∃ c : Idx (Fin n) d → ℤ, Reads k f (iev c) ∧ ∀ i, (c i).natAbs ≤ m

theorem sufficient (k : Kind) (d n : ℕ) : Suffices k d n ⌊detBound (count d n)⌋₊ := by
  intro f p hp hr
  obtain ⟨c,hc,hb⟩ := upper hp hr
  refine ⟨c,hc,fun i => Nat.le_floor ?_⟩
  simpa [count] using hb i

theorem finite_bound (k : Kind) (d n : ℕ) : ∃ m, Suffices k d n m := ⟨_, sufficient k d n⟩

def worst (k : Kind) (d n : ℕ) := Nat.find (finite_bound k d n)

theorem worst_spec (k : Kind) (d n : ℕ) : Suffices k d n (worst k d n) :=
  Nat.find_spec (finite_bound k d n)

theorem worst_min {k : Kind} {d n m : ℕ} (h : Suffices k d n m) : worst k d n ≤ m :=
  Nat.find_min' (finite_bound k d n) h

theorem worst_le (k : Kind) (d n : ℕ) : (worst k d n:ℝ) ≤ detBound (count d n) :=
  (Nat.cast_le.mpr (worst_min (sufficient k d n))).trans (Nat.floor_le (Real.sqrt_nonneg _))

theorem worst_pos (k : Kind) (d n : ℕ) : 0 < worst k d n := by
  let p := mon (∅ : Finset (Fin n))
  have hp : p ∈ Poly (Fin n) d := mon_mem (by simp)
  have he (x) : p x = 1 := by simp [p,mon]
  let f := fun _ : Fin n → Bool => k = .sign
  have hr : Reads k f p := by cases k <;> intro x <;> simp [f,he]
  obtain ⟨c,hc,h⟩ := worst_spec k d n f p hp hr
  by_contra! hn
  have h0 (i) : c i = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero ((h i).trans hn))
  let x := fun _ : Fin n => false
  have hz : iev c x = 0 := by simp [iev,eval_apply,h0]
  have hx : (match k with
      | .sign => (f x → 0 < iev c x) ∧ (¬ f x → iev c x < 0)
      | .exact => f x ↔ iev c x = 0) := by cases k <;> exact hc x
  cases k <;> simp [f,hz] at hx

theorem large_eval {k : Kind} {d n : ℕ} {L : ℝ} (h : Hard (Fin n) d k L) :
    L ≤ (count d n : ℝ) * worst k d n := by
  obtain ⟨f,p,hp,hr,hh⟩ := h
  obtain ⟨c,hc,hb⟩ := worst_spec k d n f p hp hr
  obtain ⟨x,hx⟩ := hh c hc
  exact hx.trans (eval_le (c:=c) (R:=(worst k d n:ℝ))
    (fun i => by simpa using (Nat.cast_le (α:=ℝ)).mpr (hb i)) x)

end Weight
