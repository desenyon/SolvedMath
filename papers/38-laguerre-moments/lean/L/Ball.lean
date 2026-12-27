module
public import L.Ops
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Positivity
@[expose] public section
namespace Lag.Pack
open Finset

structure Ball (l : ℕ → Prop) where
  w : ℕ
  e : ℕ
  deps : Bool

structure Model (l : ℕ → Prop) (s : ℕ → ℝ) : Prop extends Chart l s where
  unit : l 0
  start : s 0 = 1
  le : ∀ i, i < width → |s i| ≤ 1

namespace Ball
variable {l : ℕ → Prop} {s : ℕ → ℝ}
def m (b : Ball l) := weight bias b.w
def ok (b : Ball l) := b.deps && decide (b.m < limit)

instance : Add (Ball l) := ⟨fun a b =>
  ⟨sumWord a.w b.w, a.e+b.e, a.ok && b.ok⟩⟩
instance : Sub (Ball l) := ⟨fun a b =>
  ⟨diffWord a.w b.w, a.e+b.e, a.ok && b.ok⟩⟩
def charge (a b : Ball l) := a.e*(b.m+b.e)+a.m*b.e
instance [DecidablePred l] : Mul (Ball l) := ⟨fun a b =>
  let z := prodWord a.w b.w
  ⟨compress l z, (charge a b + waste l z)/scale + 1 + width, a.ok && b.ok⟩⟩

def Fits (s : ℕ → ℝ) (a : Ball l) (x : ℝ) : Prop :=
  a.ok = true → ∃ f, Code l a.w f ∧ |scale*x - bill s f| ≤ a.e

theorem ok_iff (a : Ball l) : a.ok = true ↔ a.deps = true ∧ weight bias a.w < limit := by
  unfold ok m;rw [Bool.and_eq_true_iff,decide_eq_true_iff]

theorem bill_bound (hs : Model l s) (f : Family) : |bill s f| ≤ mass f := by
  simp only [bill,mass,Nat.cast_sum,Nat.cast_natAbs,Int.cast_abs]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hs.le i (mem_range.mp hi))

namespace Fits
variable {a b : Ball l} {x y : ℝ} (ha : Fits s a x) (hb : Fits s b y)

include ha hb
theorem add : Fits s (a+b) (x+y) := by
  intro h
  obtain ⟨hd,hw⟩ := (ok_iff _).mp h
  obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp (show (a.ok && b.ok) = true from hd)
  obtain ⟨f,hf,ef⟩ := ha hu
  obtain ⟨g,hg,eg⟩ := hb hv
  refine ⟨_,hf.add hg hw,?_⟩
  change |(scale:ℝ)*(x+y)-bill s (f+g)| ≤ ((a.e+b.e:ℕ):ℝ)
  rw [Nat.cast_add,bill_add,mul_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add ef eg)

theorem sub : Fits s (a-b) (x-y) := by
  intro h
  obtain ⟨hd,hw⟩ := (ok_iff _).mp h
  obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp (show (a.ok && b.ok) = true from hd)
  obtain ⟨f,hf,ef⟩ := ha hu
  obtain ⟨g,hg,eg⟩ := hb hv
  refine ⟨_,hf.sub hg hw,?_⟩
  change |(scale:ℝ)*(x-y)-bill s (f-g)| ≤ ((a.e+b.e:ℕ):ℝ)
  rw [Nat.cast_add,bill_sub,mul_sub,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add ef eg)

end Fits
end Ball
end Lag.Pack
