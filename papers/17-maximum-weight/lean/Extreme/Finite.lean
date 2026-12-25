module
public import Extreme.Response
public import Weight.Gate

@[expose] public section
noncomputable section
namespace Extreme
open Finset Weight

/-- Maximum, over allowed degrees, of the least sufficient total gate weight. -/
def W (n : ℕ) := (range (n+1)).sup (fun d => gateWeight d n)

theorem gate_le {d n : ℕ} (hd : d ≤ n) : gateWeight d n ≤ W n :=
  le_sup (f:=fun d => gateWeight d n) (mem_range.mpr (by omega : d < n+1))

theorem pos (n : ℕ) : 0 < W n := (gate_pos n n).trans_le (gate_le le_rfl)

theorem total_bound {d n : ℕ} (c : Idx (Fin n) d → ℤ) (x : Fin n → Bool) :
    |iev c x| ≤ (Total c:ℝ) := by
  rw [iev,eval_apply,Total,Nat.cast_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro i _
  rcases mon_bit i.val x with h|h <;> simp [h]

theorem from_spike {d n : ℕ} {L : ℝ} (hd : d ≤ n) (h : Hard (Fin n) d .sign L) :
    L ≤ 2*(W n:ℝ)+1 := by
  obtain ⟨f,p,hp,hr,hh⟩ := h
  obtain ⟨c,hc,hb⟩ := gate_spec d n f p hp (as_gate hr)
  obtain ⟨b,hb',e⟩ := linear_shift hc
  obtain ⟨x,hx⟩ := hh b hb'
  rw [e] at hx
  have hl : (Total c : ℝ) ≤ W n := by exact_mod_cast hb.trans (gate_le hd)
  refine (hx.trans (abs_add_le ..)).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_one]
  linarith [total_bound c x]

theorem finite_lower {n k m : ℕ} (hk : 0 < k)
    (hn : m*(2*k) + k.centralBinom + 2 ≤ n) :
    (2:ℝ)^(k.centralBinom^m) ≤ 2*(W n:ℝ)+1 := by
  let : Fact (1 < k.centralBinom) := ⟨Nat.two_le_centralBinom k hk⟩
  obtain ⟨A⟩ := alphabet k
  apply from_spike (d:=m*k+1)
  · rw [show m*(2*k) = 2*(m*k) by ring] at hn
    omega
  apply ((A.amplitude m).hard .sign).pad
  simpa only [Var,Data,Tag,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,ZMod.card,← add_assoc] using hn

theorem count_bounds (d n : ℕ) : 0 < count d n ∧ count d n ≤ 2^n := by
  refine ⟨Fintype.card_pos,?_⟩
  rw [count,Fintype.card_coe]
  have h := card_le_univ (mons (Fin n) d)
  simpa using h

theorem upper_log (n : ℕ) :
    Real.log (W n) ≤ ((2:ℝ)^n+1)*((n:ℝ)*Real.log 2) := by
  obtain ⟨d,_,he⟩ := exists_mem_eq_sup (range (n+1))
    (nonempty_range_iff.mpr (by omega)) (fun d => gateWeight d n)
  change W n = gateWeight d n at he
  obtain ⟨hp,hb⟩ := count_bounds d n
  have h1 : (0:ℝ) < count d n := by exact_mod_cast hp
  have h2 : (count d n : ℝ) ≤ (2:ℝ)^n := by exact_mod_cast hb
  have hg : (W n:ℝ) ≤ (count d n:ℝ) * detBound (count d n) := by
    rw [he]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (worst_le .sign d n) h1.le)
    exact_mod_cast gate_min (covers_max d n)
  have hw : (0:ℝ) < W n := by exact_mod_cast pos n
  have hl := Real.log_le_log hw hg
  have hd : 0 < detBound (count d n) := by unfold detBound;positivity
  rw [Real.log_mul h1.ne' hd.ne',detBound,Real.log_sqrt (by positivity),Real.log_pow] at hl
  have hc := Real.log_le_log h1 h2
  rw [Real.log_pow] at hc
  have h0 : 0 ≤ Real.log (count d n) := Real.log_nonneg (by exact_mod_cast hp)
  apply hl.trans
  calc
    _ ≤ ((count d n:ℝ)+1) * Real.log (count d n) := by nlinarith
    _ ≤ _ := mul_le_mul (by linarith) hc h0 (by positivity)

end Extreme
