import Monotone
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Transfer the integer theorem to arbitrary nonnegative real weights
by rounding up on a fine grid. Zero weights are allowed. -/
open Finset
namespace Frankl
noncomputable section
variable {V X : Type} [DecidableEq V] [Fintype X]
    {r : X → Finset V} {w : X → ℝ}

def ground (r : X → Finset V) := univ.biUnion r
def score (r : X → Finset V) (w : X → ℝ) (y : V) : ℝ :=
  ∑ a, w a * (sign y (r a):ℝ)

structure Mass (r : X → Finset V) (w : X → ℝ) : Prop where
  pos : ∀ a, 0 ≤ w a
  inc : ∀ ⦃a b⦄, r a ⊆ r b → w a ≤ w b

def RealVersion : Prop :=
  ∀ (V X : Type) [DecidableEq V] [Fintype X] (r : X → Finset V) (w : X → ℝ),
    Table r → Mass r w → ∃ y ∈ ground r, 0 ≤ score r w y

theorem Table.has_ground (t : Table r) : (ground r).Nonempty := by
  obtain ⟨a,y,h⟩ := t.live
  exact ⟨y,mem_biUnion.mpr ⟨a,mem_univ _,h⟩⟩

theorem Table.locate (t : Table r) {k : X → ℕ} (p : ∀ a, 0 < k a) {y : V}
    (h : 0 ≤ ∑ a, (k a:ℤ) * sign y (r a)) : y ∈ ground r := by
  by_contra hn
  obtain ⟨a,_,_⟩ := t.live
  apply h.not_gt
  apply sum_neg
  · intro b _
    have d : y ∉ r b := fun e => hn (mem_biUnion.mpr ⟨b,mem_univ _,e⟩)
    simp [sign,d,p]
  exact ⟨a,mem_univ _⟩

def mesh (n : ℕ) (w : X → ℝ) (a : X) : ℕ := ⌊(n:ℝ)*w a⌋₊ + 1

theorem Mass.round_score (m : Mass r w) (n : ℕ) (y : V) :
    (∑ a, (mesh n w a:ℝ) * (sign y (r a):ℝ)) ≤
    (n:ℝ)*score r w y + (Fintype.card X : ℝ) := by
  have e : (Fintype.card X:ℝ) = ∑ _ : X, (1:ℝ) := by simp
  rw [score,mul_sum,e,← sum_add_distrib]
  apply sum_le_sum
  intro a _
  have h := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (m.pos a))
  have h' := Nat.lt_floor_add_one ((n:ℝ)*w a)
  unfold mesh sign
  split <;> simp only [Nat.cast_add,Nat.cast_one,Int.cast_neg,Int.cast_one] <;> linarith

theorem real_of_weighted (hf : Weighted) : RealVersion := by
  intro V X _ _ r w t m
  obtain ⟨z,hz,hm⟩ := exists_max_image (ground r) (score r w) t.has_ground
  refine ⟨z,hz,?_⟩
  by_contra! h
  obtain ⟨n,d⟩ := exists_nat_gt ((Fintype.card X:ℝ) / -score r w z)
  have big := (div_lt_iff₀ (neg_pos.mpr h)).mp d
  have inc : Rising r (mesh n w) := fun _ _ e =>
    Nat.succ_le_succ (Nat.floor_mono (mul_le_mul_of_nonneg_left (m.inc e) (Nat.cast_nonneg _)))
  have p (a) : 0 < mesh n w a := Nat.succ_pos _
  obtain ⟨y,b⟩ := hf V X r (mesh n w) t inc p
  have top := mul_le_mul_of_nonneg_left (hm y (t.locate p b)) (Nat.cast_nonneg n (α := ℝ))
  have c : (0:ℝ) ≤ ((∑ a, (mesh n w a:ℤ)*sign y (r a):ℤ):ℝ) := Int.cast_nonneg b
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast] at c
  linarith only [c,m.round_score n y,top,big]

theorem weighted_of_real (h : RealVersion) : Weighted := by
  intro V X _ _ r w t m _
  have mass : Mass r (fun a => (w a:ℝ)) :=
    ⟨fun _ => Nat.cast_nonneg _, fun _ _ e => Nat.cast_le.mpr (m e)⟩
  obtain ⟨y,_,g⟩ := h V X r _ t mass
  refine ⟨y,Int.cast_nonneg_iff (R := ℝ) |>.mp ?_⟩
  simpa only [score,Int.cast_sum,Int.cast_mul,Int.cast_natCast] using g

theorem real_iff : Conjecture ↔ RealVersion :=
  weighted_iff.trans ⟨real_of_weighted,weighted_of_real⟩
end
end Frankl
