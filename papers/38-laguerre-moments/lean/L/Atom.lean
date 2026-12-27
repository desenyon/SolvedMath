module
public import L.Window
public import Mathlib.Tactic.FieldSimp
@[expose] public section
namespace Lag.Pack
open Finset
def spike (i n : ℕ) : Family := fun j => if i=j then n else 0

variable {i n : ℕ} (hi : i < width)
include hi
theorem spike_mass (n : ℕ) : mass (spike i n) = n := by
  simp [mass,spike,apply_ite Int.natAbs,mem_range.mpr hi]

theorem bill_spike (n : ℕ) (s : ℕ → ℝ) : bill s (spike i n) = (n:ℝ) * s i := by
  simp [bill,spike,ite_mul,mem_range.mpr hi]

theorem point_word (hn : n < limit) : pad bias + n*base^i = chart bias (spike i n) := by
  have h := chart_cast (size_pad (by rw [spike_mass hi];exact hn : mass (spike i n) < limit))
  apply Nat.cast_injective (R:=ℤ)
  rw [h]
  simp [bill,spike,ite_mul,mem_range.mpr hi,gold]
omit hi

namespace Ball
variable {l : ℕ → Prop} {s : ℕ → ℝ} {a : Ball l} {x : ℝ}

def atom (i n : ℕ) : Ball l := ⟨pad bias + n*base^i,0,decide (n < limit)⟩
def plain (n : ℕ) : Ball l := atom 0 n
def exactNat (n : ℕ) : Ball l := plain (n*scale)
def bare (a : Ball l) : Ball l := ⟨a.w,0,a.deps⟩
def bump (a : Ball l) (n : ℕ) : Ball l := ⟨a.w,a.e+n,a.deps⟩
def center (a : Ball l) : ℕ := a.w % base - bias

theorem fits_atom (s : ℕ → ℝ) (hi : i < width) (hl : l i) (n : ℕ) :
    Fits s (atom (l:=l) i n) ((n:ℝ)/scale*s i) := by
  intro h
  have hn : n < limit := of_decide_eq_true ((ok_iff _).mp h).1
  refine ⟨spike i n,⟨point_word hi hn,?_,(spike_mass hi n).trans_lt hn⟩,?_⟩
  · intro j _ hj
    by_cases he : i=j
    · exact he ▸ hl
    simp [spike,he] at hj
  rw [bill_spike hi]
  have hp : 0 < (scale:ℝ) := by exact_mod_cast scale_pos
  rw [←mul_assoc,mul_div_cancel₀ _ hp.ne',sub_self,abs_zero]
  exact Nat.cast_nonneg _

theorem fits_plain (hs : Model l s) (n : ℕ) :
    Fits s (plain (l:=l) n) ((n:ℝ)/scale) := by
  simpa only [plain,hs.start,mul_one] using fits_atom s (by decide : 0 < width) hs.unit n

theorem fits_nat (hs : Model l s) (n : ℕ) :
    Fits s (exactNat (l:=l) n) (n:ℝ) := by
  have hp : 0 < (scale:ℝ) := by exact_mod_cast scale_pos
  simpa only [exactNat,Nat.cast_mul,mul_div_cancel_right₀ _ hp.ne'] using fits_plain hs (n*scale)

theorem Fits.bare (h : Fits s a x) : ∃ z, Fits s a.bare z := by
  by_cases ho : a.ok = true
  · obtain ⟨f,hf,_⟩ := h ho
    refine ⟨bill s f / scale,fun _ => ⟨f,hf,?_⟩⟩
    have hp : 0 < (scale:ℝ) := by exact_mod_cast scale_pos
    rw [mul_div_cancel₀ _ hp.ne',sub_self,abs_zero]
    exact Nat.cast_nonneg _
  exact ⟨0,fun hv => (ho hv).elim⟩

theorem Fits.enlarge {y : ℝ} (h : Fits s a x) {n : ℕ}
    (he : a.ok = true → |scale*(y-x)| ≤ n) : Fits s (a.bump n) y := by
  intro hv
  obtain ⟨f,hf,hx⟩ := h hv
  refine ⟨f,hf,?_⟩
  change _ ≤ ((a.e+n:ℕ):ℝ)
  rw [Nat.cast_add,show (scale:ℝ)*y-bill s f = scale*x-bill s f+scale*(y-x) by ring]
  exact (abs_add_le _ _).trans (add_le_add hx (he hv))

end Ball
end Lag.Pack
