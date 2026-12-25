module
public import Weight.Core

@[expose] public section
noncomputable section
namespace Weight
open Filter Topology Finset
open scoped Classical

variable {n d : ℕ}

/-- The convention that a polynomial value of zero yields the positive answer. -/
def Gate (f : (Fin n → Bool) → Prop) (p : (Fin n → Bool) → ℝ) : Prop :=
  ∀ x, f x ↔ 0 ≤ p x

def Total (c : Idx (Fin n) d → ℤ) : ℕ := ∑ i, (c i).natAbs

def Covers (d n m : ℕ) : Prop :=
  ∀ (f : (Fin n → Bool) → Prop) (p : (Fin n → Bool) → ℝ), p ∈ Poly (Fin n) d →
    Gate f p → ∃ c : Idx (Fin n) d → ℤ, Gate f (iev c) ∧ Total c ≤ m

theorem as_gate {f : (Fin n → Bool) → Prop} {p : (Fin n → Bool) → ℝ}
    (hp : Reads .sign f p) : Gate f p := by
  intro x
  exact ⟨fun h => ((hp x).1 h).le,fun h => by_contra fun hn => (not_lt_of_ge h) ((hp x).2 hn)⟩

theorem as_strict {f : (Fin n → Bool) → Prop} {p : (Fin n → Bool) → ℝ}
    (hp : p ∈ Poly (Fin n) d) (hg : Gate f p) :
    ∃ q ∈ Poly (Fin n) d, Reads .sign f q := by
  obtain ⟨q,hq,hm⟩ := normalize hp
  refine ⟨q + ((1:ℝ)/2) • mon ∅,(Poly _ _).add_mem hq
    ((Poly _ _).smul_mem _ (mon_mem (by simp))),?_⟩
  intro x
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mon,prod_empty,mul_one,hg x]
  constructor
  · intro h
    rcases h.eq_or_lt with he|he
    · rw [(hm x).1 he.symm];norm_num
    · linarith [(hm x).2.1 he]
  · intro h
    linarith [(hm x).2.2 (lt_of_not_ge h)]

theorem covers_max (d n : ℕ) : Covers d n (count d n * worst .sign d n) := by
  intro f p hp hr
  obtain ⟨q,hq,hf⟩ := as_strict hp hr
  obtain ⟨c,hc,hb⟩ := worst_spec .sign d n f q hq hf
  refine ⟨c,as_gate hc,?_⟩
  simpa [count,Total] using (sum_le_sum (s:=univ) (fun i _ => hb i))

theorem finite_total (d n : ℕ) : ∃ m, Covers d n m := ⟨_,covers_max d n⟩

def gateWeight (d n : ℕ) := Nat.find (finite_total d n)

theorem gate_spec (d n : ℕ) : Covers d n (gateWeight d n) := Nat.find_spec (finite_total d n)

theorem gate_min {m : ℕ} (h : Covers d n m) : gateWeight d n ≤ m :=
  Nat.find_min' (finite_total d n) h

theorem linear_shift {f : (Fin n → Bool) → Prop} {c : Idx (Fin n) d → ℤ}
    (hc : Gate f (iev c)) :
    ∃ b : Idx (Fin n) d → ℤ, Reads .sign f (iev b) ∧ ∀ i, (b i).natAbs ≤ 2 * Total c + 1 := by
  let z : Idx (Fin n) d := ⟨∅,by simp⟩
  let b := fun i => 2 * c i + if i = z then 1 else 0
  have he (x) : iev b x = 2 * iev c x + 1 := by
    rw [iev,iev,eval_apply,eval_apply]
    simp only [b,Int.cast_add,Int.cast_mul,Int.cast_ofNat,apply_ite ((↑) : ℤ → ℝ),
      Int.cast_one, Int.cast_zero,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
    simp [ite_mul,z,mon]
  refine ⟨b,?_,?_⟩
  · intro x
    rw [he,hc x]
    constructor
    · intro h;linarith
    · intro h
      have hneg := lt_of_not_ge h
      have hb := iev_gap c x hneg.ne
      rw [abs_of_neg hneg] at hb
      linarith
  intro i
  have h1 : (c i).natAbs ≤ Total c := single_le_sum (f:=fun j => (c j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add
    (by rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left 2 h1) (by split <;> decide))

theorem gate_compare (d n : ℕ) :
    worst .sign d n ≤ 2 * gateWeight d n + 1 ∧
    gateWeight d n ≤ count d n * worst .sign d n := by
  refine ⟨worst_min ?_,gate_min (covers_max d n)⟩
  intro f p hp hr
  obtain ⟨c,hc,hb⟩ := gate_spec d n f p hp (as_gate hr)
  obtain ⟨b,h,h1⟩ := linear_shift hc
  exact ⟨b,h,fun i => (h1 i).trans (by omega)⟩

theorem gate_pos (d n : ℕ) : 0 < gateWeight d n := by
  have hp : (-mon (∅ : Finset (Fin n))) ∈ Poly (Fin n) d :=
    (Poly _ _).neg_mem (mon_mem (by simp))
  obtain ⟨c,hc,hb⟩ := gate_spec d n (fun _ => False) _ hp (by intro x;simp [mon])
  have hn : ¬0 ≤ iev c (fun _ => false) := fun h => (hc _).mpr h
  by_contra! hz
  have h0 (i) : c i = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero
    ((show (c i).natAbs ≤ Total c from single_le_sum (f:=fun j => (c j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (hb.trans hz)))
  exact hn (by simp [iev,eval_apply,h0])

theorem sharp_gate {d : ℕ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => Real.log (gateWeight d n) / ((n:ℝ)^d * Real.log n))
      atTop (𝓝 ((d:ℝ)/(2*d.factorial))) := by
  have hs : Tendsto (fun n => Real.log (worst .sign d n) / scale d n) atTop (𝓝 (lead d)) :=
    sharp .sign hd
  have hz : Tendsto (fun n => Real.log 3 / scale d n) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    have hh : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    apply tendsto_atTop_mono' atTop _ hh
    filter_upwards [eventually_gt_atTop 1] with n hn
    have he : 1 < (n:ℝ) := by exact_mod_cast hn
    exact le_mul_of_one_le_left (Real.log_pos he).le (one_le_pow₀ he.le)
  have hlo := hs.sub hz
  have hhi := (log_loss hd).add hs
  rw [sub_zero] at hlo
  rw [zero_add] at hhi
  change Tendsto (fun n => Real.log (gateWeight d n) / scale d n) atTop (𝓝 (lead d))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have h : (worst .sign d n:ℝ) ≤ 3 * (gateWeight d n:ℝ) := by
      exact_mod_cast (show worst .sign d n ≤ 3 * gateWeight d n by
        have := gate_pos d n
        have := (gate_compare d n).1
        omega)
    have hp : 0 < (worst .sign d n:ℝ) := by exact_mod_cast worst_pos .sign d n
    have hq : 0 < (gateWeight d n:ℝ) := by exact_mod_cast gate_pos d n
    have he := Real.log_le_log hp h
    rw [Real.log_mul (by norm_num) hq.ne'] at he
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (scale_pos d hn).le
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have h : (gateWeight d n:ℝ) ≤ (count d n:ℝ) * worst .sign d n := by
      exact_mod_cast (gate_compare d n).2
    have hp : 0 < (worst .sign d n:ℝ) := by exact_mod_cast worst_pos .sign d n
    have hq : 0 < (gateWeight d n:ℝ) := by exact_mod_cast gate_pos d n
    have hm : 0 < (count d n:ℝ) := by exact_mod_cast count_pos d n
    have he := Real.log_le_log hq h
    rw [Real.log_mul hm.ne' hp.ne'] at he
    rw [← add_div]
    exact div_le_div_of_nonneg_right he (scale_pos d hn).le

end Weight
