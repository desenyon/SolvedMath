import Descent.Mass

/-! Weighted counts of senders, neutral rows and zeros. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W] {r : V → V → Prop}
  {s : W → W → Prop} {T : Finset V} {S : Finset W} {g : V → W} {d : ℕ}
  {x y z w : V} {i j a t : W}

def miss (r : V → V → Prop) (u z : V) : ℤ := 1 - (mark r u z + blank r u z)

def amount (q : V → ℤ) (f : V → V → ℤ) (g : V → W) (T : Finset V) (i : W) (z : V) :=
  ∑ x ∈ part g T i, q x * f x z

namespace Loads
variable {q : V → ℤ} {Q : ℤ} (h : Loads r d T g s S q Q)
include h
local notation "P" => amount q (mark r) g T
local notation "N" => amount q (blank r) g T
local notation "Z" => amount q (miss r) g T

theorem nonneg (f : V → V → ℤ) (hf : ∀ x, 0 ≤ f x z) : 0 ≤ amount q f g T i z :=
  sum_nonneg fun x hx => mul_nonneg (h.charges.pos x (mem_part.mp hx).1).le (hf x)

theorem amount_pos (f : V → V → ℤ) (hf : ∀ x, 0 ≤ f x z) :
    0 < amount q f g T i z ↔ ∃ x ∈ part g T i, 0 < f x z := by
  constructor
  · intro hp
    by_contra hn
    push Not at hn
    exact (not_lt.mpr (sum_nonpos (fun x hx => mul_nonpos_of_nonneg_of_nonpos
      (h.charges.pos x (mem_part.mp hx).1).le (hn x hx)))) hp
  rintro ⟨x,hx,he⟩
  exact sum_pos' (fun u hu => mul_nonneg (h.charges.pos u (mem_part.mp hu).1).le (hf u))
    ⟨x,hx,mul_pos (h.charges.pos x (mem_part.mp hx).1) he⟩

theorem sends : 0 < P i z ↔ ∃ x ∈ part g T i, r x z := by
  rw [h.amount_pos _ (fun u => (bounds r u z).1)]
  have he (x : V) : 0 < mark r x z ↔ r x z := by unfold mark; split <;> simp_all
  simp_rw [he]

theorem vacant : 0 < N i z ↔ ∃ x ∈ part g T i, z ∈ neutral r x := by
  rw [h.amount_pos _ (fun u => (bounds r u z).2.1)]
  have he (x : V) : 0 < blank r x z ↔ z ∈ neutral r x := by unfold blank; split <;> simp_all
  simp_rw [he]

theorem misses : 0 < Z i z ↔ ∃ x ∈ part g T i, entry r x z = 0 := by
  rw [h.amount_pos _ (fun u => by unfold miss; have := bounds r u z;omega)]
  have eq (x : V) : 0 < miss r x z ↔ entry r x z = 0 := by
    have := bounds r x z
    unfold miss entry
    omega
  simp_rw [eq]

theorem limits (hi : i ∈ S) (z : V) :
    0 ≤ P i z ∧ 0 ≤ N i z ∧ 0 ≤ Z i z ∧ P i z + N i z + Z i z = Q := by
  refine ⟨h.nonneg _ (fun u => (bounds r u z).1),h.nonneg _ (fun u => (bounds r u z).2.1),
    h.nonneg _ (fun u => by unfold miss; have := bounds r u z; omega),?_⟩
  unfold amount
  rw [← sum_add_distrib,← sum_add_distrib,← h.volume i hi]
  exact sum_congr rfl fun x _ => by rw [← mul_add,← mul_add,miss,add_sub_cancel,mul_one]

theorem balance (z : V) : ∑ i ∈ S, P i z = ∑ i ∈ S, N i z := by
  have e := h.charges.column z
  simp only [entry,mul_sub,sum_sub_distrib,sub_eq_zero] at e
  unfold amount
  rw [h.split,h.split,e]

theorem row_total (hi : i ∈ S) : ∑ z, Z i z = Q*((d:ℤ) - slack V d) := by
  have e (u) (hu : u ∈ part g T i) : ∑ z, miss r u z = (d:ℤ) - slack V d := by
    have k := h.core.rows u (mem_part.mp hu).1
    simp only [miss,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
      mul_one,total_mark,total_blank,k.1,k.2,slack]
    omega
  unfold amount
  rw [sum_comm,← h.volume i hi,sum_mul]
  exact sum_congr rfl fun u hu => by rw [← mul_sum,e u hu]

end Loads
end
end Triangle
