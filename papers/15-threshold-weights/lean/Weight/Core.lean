module

public import Weight.Compare

@[expose] public section
noncomputable section
namespace Weight
open Filter Topology
open scoped Classical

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

/-- The sharp leading constant, simultaneously for strict sign and exact zero tests. -/
theorem sharp (k : Kind) {d : ℕ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => Real.log (worst k d n) / ((n:ℝ)^d * Real.log n))
      atTop (𝓝 ((d:ℝ)/(2*d.factorial))) := by
  change Tendsto (fun n => Real.log (worst k d n) / scale d n) atTop (𝓝 (lead d))
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨c,bc,ch⟩ := exists_between (max_lt hb (lead_pos hd))
    obtain ⟨hbc,hc⟩ := max_lt_iff.mp bc
    filter_upwards [Colors.hard_large hd k ch hc,
      (log_loss hd).eventually_lt_const (sub_pos.mpr hbc),
      eventually_gt_atTop 1] with n hn hL hn'
    have hw : 0 < (worst k d n:ℝ) := by exact_mod_cast worst_pos k d n
    have hm : 0 < (count d n:ℝ) := by exact_mod_cast count_pos d n
    have he := Real.log_le_log (Real.exp_pos _) (large_eval hn)
    rw [Real.log_exp, Real.log_mul hm.ne' hw.ne'] at he
    rw [lt_div_iff₀ (scale_pos d hn')]
    rw [div_lt_iff₀ (scale_pos d hn')] at hL
    linarith
  · intro b hb
    filter_upwards [(log_det_bound d).eventually_lt_const hb,eventually_gt_atTop 1] with n hn hn'
    have hw : 0 < (worst k d n:ℝ) := by exact_mod_cast worst_pos k d n
    exact (div_le_div_of_nonneg_right (Real.log_le_log hw (worst_le k d n))
      (scale_pos d hn').le).trans_lt hn

end Weight
