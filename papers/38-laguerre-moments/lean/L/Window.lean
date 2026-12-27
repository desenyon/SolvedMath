module
public import L.Budget
@[expose] public section
namespace Lag.Pack
open Finset

theorem front {f : Family} (h : mass f < bias) :
    chart bias f % base = up bias (f 0) := by
  have h0 : 0 < width := by decide
  rw [chart,digits,show width = 168+1 by rfl,row_succ,Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (up_bound bias_room h 0 h0)

theorem front_cast {f : Family} (h : mass f < bias) :
    ((chart bias f % base:ℕ):ℝ) = bias + (f 0:ℝ) := by
  rw [front h]
  have hn : ((up bias (f 0) : ℕ) : ℤ) = bias + f 0 := by
    have hh := (digit_bound (f:=f) (i:=0) (by decide)).trans_lt h
    unfold up
    omega
  exact_mod_cast hn

namespace Ball
variable {l : ℕ → Prop} {s : ℕ → ℝ} {a : Ball l} {x : ℝ}

def floor (a : Ball l) : ℕ := 2*(a.w % base) - (2*bias+a.m+a.e)
def size (a : Ball l) : ℕ := a.m+a.e
def green (a : Ball l) : Bool := a.ok && decide (0 < a.floor)

theorem bill_center (hs : Model l s) (f : Family) : 2*(f 0:ℝ) ≤ bill s f + mass f := by
  unfold bill mass
  rw [Nat.cast_sum,←sum_add_distrib]
  have h (i) (hi : i ∈ range width) : 0 ≤ (f i : ℝ) * s i + ((f i).natAbs:ℝ) := by
    rw [Nat.cast_natAbs,Int.cast_abs]
    have hi' := hs.le i (mem_range.mp hi)
    have hle : |(f i:ℝ)*s i| ≤ |(f i:ℝ)| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hi'
    linarith [(abs_le.mp hle).1]
  refine le_trans ?_ (single_le_sum h (mem_range.mpr (show 0 < width by decide)))
  rw [hs.start,mul_one,Nat.cast_natAbs,Int.cast_abs]
  linarith [le_abs_self (f 0:ℝ)]

theorem Fits.size_le (hs : Model l s) (ha : Fits s a x) (ho : a.ok = true) :
    |scale*x| ≤ a.size := by
  obtain ⟨f,hf,he⟩ := ha ho
  rw [size,m,hf.weight,Nat.cast_add]
  have h := (abs_add_le (bill s f) (scale*x-bill s f)).trans (add_le_add (bill_bound hs f) he)
  simpa only [add_sub_cancel] using h

theorem Fits.floor_le (hs : Model l s) (ha : Fits s a x) (ho : a.ok = true)
    (h : 0 < a.floor) : (a.floor:ℝ) ≤ scale*x := by
  obtain ⟨f,hf,he⟩ := ha ho
  have hc := bill_center hs f
  unfold floor at *
  rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,m,hf.weight,hf.word,front_cast (size_pad hf.size)]
  linarith [(abs_le.mp he).1]

theorem Fits.positive (hs : Model l s) (ha : Fits s a x) (ho : a.green = true) : 0 < x := by
  rw [green,Bool.and_eq_true_iff,decide_eq_true_iff] at ho
  have hh := lt_of_lt_of_le (Nat.cast_pos.mpr ho.2) (ha.floor_le hs ho.1 ho.2)
  exact pos_of_mul_pos_right hh (Nat.cast_nonneg _)

end Ball
end Lag.Pack
