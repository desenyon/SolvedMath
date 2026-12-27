module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Basic.Real.Basic
@[expose] public section
namespace Lag.Pack
open Finset

def W : ℕ := 128
def base : ℕ := 2^W
def width : ℕ := 169
def row (n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i * base^i
def digits (f : ℕ → ℕ) := row width f

theorem base_pos : 0 < base := by decide

theorem row_succ (n : ℕ) (f : ℕ → ℕ) :
    row (n+1) f = f 0 + base * row n (fun i => f (i+1)) := by
  rw [row,sum_range_succ',add_comm,pow_zero,mul_one,row,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem row_and {n : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ i < n, f i < base) (hg : ∀ i < n, g i < base) :
    (row n f &&& row n g) = row n (fun i => f i &&& g i) := by
  induction n generalizing f g with
  | zero => simp [row]
  | succ n ih =>
    rw [row_succ,row_succ,row_succ]
    have aux (f : ℕ → ℕ) (h : ∀ i < n+1, f i < base) (u : ℕ) :
        (f 0 + base * u) / base = u ∧ (f 0 + base * u) % base = f 0 :=
      (Nat.div_mod_unique base_pos).mpr ⟨rfl,h 0 (by omega)⟩
    refine (Nat.mod_add_div _ base).symm.trans ?_
    have div (u v : ℕ) : (u &&& v) / base = (u / base &&& v / base) :=
      Nat.and_div_two_pow
    have md (u v : ℕ) : (u &&& v) % base = (u % base &&& v % base) :=
      Nat.and_mod_two_pow
    rw [div,md,(aux _ hf _).1,(aux _ hg _).1,(aux _ hf _).2,(aux _ hg _).2,
      ih (fun i hi => hf (i+1) (by omega)) (fun i hi => hg (i+1) (by omega))]

theorem digits_and {f g : ℕ → ℕ}
    (hf : ∀ i < width, f i < base) (hg : ∀ i < width, g i < base) :
    (digits f &&& digits g) = digits (fun i => f i &&& g i) :=
  row_and hf hg

theorem digits_congr {f g : ℕ → ℕ} (h : ∀ i < width, f i = g i) :
    digits f = digits g := by
  unfold digits row
  exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem digits_add (f g : ℕ → ℕ) : digits f + digits g = digits (fun i => f i + g i) := by
  simp [digits,row,add_mul,sum_add_distrib]

theorem digits_scale (c : ℕ) (f : ℕ → ℕ) : c * digits f = digits (fun i => c*f i) := by
  simp [digits,row,mul_sum,mul_assoc]

theorem digits_sub {f g : ℕ → ℕ} (h : ∀ i < width, g i ≤ f i) :
    digits f - digits g = digits (fun i => f i - g i) := by
  have he : digits f = digits (fun i => f i - g i) + digits g := by
    rw [digits_add]
    exact digits_congr fun i hi => (Nat.sub_add_cancel (h i hi)).symm
  rw [he,Nat.add_sub_cancel]

theorem digits_mod (f : ℕ → ℕ) (h : ∑ i ∈ range width, f i < base-1) :
    digits f % (base-1) = ∑ i ∈ range width, f i := by
  have hm : base % (base-1) = 1 := by decide
  have e (i : ℕ) : (f i * base^i) % (base-1) = f i % (base-1) := by
    rw [Nat.mul_mod,Nat.pow_mod,hm,one_pow,show 1 % (base-1) = 1 by decide,mul_one,Nat.mod_mod]
  unfold digits row
  rw [sum_nat_mod]
  simp_rw [e]
  rw [←sum_nat_mod,Nat.mod_eq_of_lt h]

end Lag.Pack
