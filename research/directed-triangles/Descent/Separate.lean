import Descent.Sources

/-! Balance excludes two first senders. A nonadjacent pair of zeros
would therefore leave less than one predecessor set of sender mass. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W] {r : V → V → Prop}
  {s : W → W → Prop} {T : Finset V} {S : Finset W} {g : V → W} {d : ℕ}
  {x y z w : V} {i j a t : W}

namespace Loads
variable {q : V → ℤ} {Q : ℤ} (h : Loads r d T g s S q Q)
include h
local notation "P" => amount q (mark r) g T
local notation "N" => amount q (blank r) g T
local notation "Z" => amount q (miss r) g T

theorem unique_start {b : W} (ha : a ∈ S) (hb : b ∈ S) (hx : 0 < Z i z)
    (hi : i ∈ S) (hp : 0 < P a z) (hq : 0 < P b z)
    (hs : ∀ u ∈ S, s u a → ¬0 < P u z) (ht : ∀ u ∈ S, s u b → ¬0 < P u z) :
    a = b := by
  classical
  by_contra ne
  have hn : b ∈ neutral s a := mem_neutral.mpr
    ⟨Ne.symm ne,fun e => ht a ha e hp,fun e => hs b hb e hq⟩
  have hd : Disjoint (leftRows s S a) (leftRows s S b) := by
    apply disjoint_left.mpr
    intro u hu hv
    exact h.wheel.separate ha hb hn (mem_left.mp hu).1 (mem_left.mp hu).2 (mem_left.mp hv).2
  let A := leftRows s S a ∪ leftRows s S b
  have sub : A ⊆ S := union_subset (fun _ hu => (mem_left.mp hu).1)
    (fun _ hv => (mem_left.mp hv).1)
  have full (u) (hu : u ∈ A) : N u z = Q :=
    (mem_union.mp hu).elim (h.full_before hp hs) (h.full_before hq ht)
  have nn := sum_le_sum_of_subset_of_nonneg sub (f := fun u => N u z)
    (fun u hu _ => (h.limits hu z).2.1)
  rw [sum_congr rfl full,sum_const,nsmul_eq_mul,card_union_of_disjoint hd,
    h.wheel.regular ha,h.wheel.regular hb,h.wheel.out_eq hb ha] at nn
  have lt : ∑ u ∈ S, (P u z + N u z) < ∑ _u ∈ S, Q := by
    apply sum_lt_sum
    · intro u hu
      have := h.limits hu z
      omega
    exact ⟨i,hi,by have := h.limits hi z;omega⟩
  rw [sum_add_distrib,h.balance z,sum_const,nsmul_eq_mul,h.wheel.order ha] at lt
  obtain ⟨v,hv⟩ := h.wheel.source ha
  have hk := card_pos.mpr (show (leftRows s S a).Nonempty from ⟨v,hv.1⟩)
  rw [h.wheel.regular ha] at hk
  have hqk := Int.mul_le_mul_of_nonneg_right
    (show (1:ℤ) ≤ (rightRows s S a).card by omega) h.positive.le
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,add_mul,mul_assoc,one_mul]
    at lt nn hqk
  omega

theorem silent (hi : i ∈ S) (hj : j ∈ S) (hn : j ∈ neutral s i)
    (hx : 0 < Z i z) (hy : 0 < Z j z) (off : ¬0 < P i z) : False := by
  classical
  have hr := h.wheel.hr
  obtain ⟨ne,e,f⟩ := mem_neutral.mp hn
  have dis : Disjoint (rightRows s S i) (rightRows s S j) := by
    apply disjoint_left.mpr
    intro u hu hv
    exact (h.wheel.before u (mem_right.mp hu).1 i (mem_left.mpr ⟨hi,(mem_right.mp hu).2⟩)
      j (mem_left.mpr ⟨hj,(mem_right.mp hv).2⟩) ne.symm).elim e f
  let E := insert i (rightRows s S i ∪ rightRows s S j)
  have sub : E ⊆ S := insert_subset hi (union_subset
    (fun _ hu => (mem_right.mp hu).1) (fun _ hv => (mem_right.mp hv).1))
  have card : (S \ E).card = (rightRows s S i).card := by
    unfold E
    rw [card_sdiff_of_subset sub,card_insert_of_notMem (by simp [hr.loopless,f]),
      card_union_of_disjoint dis,h.wheel.out_eq hj hi,h.wheel.order hi]
    omega
  have hz (u) (hu : u ∈ E) : P u z = 0 := by
    have no : ¬0 < P u z := by
      rcases mem_insert.mp hu with rfl|hu
      · exact off
      exact (mem_union.mp hu).elim (fun k => h.prevent (mem_right.mp k).2 hx)
        (fun k => h.prevent (mem_right.mp k).2 hy)
    have := h.limits (sub hu) z
    omega
  have lt : ∑ u ∈ S \ E, P u z < ∑ _u ∈ S \ E, Q := by
    apply sum_lt_sum
    · intro u hu
      have := h.limits (mem_sdiff.mp hu).1 z
      omega
    exact ⟨j,by simp [E,hj,e,ne,hr.loopless],by have := h.limits hj z;omega⟩
  have eq := sum_sdiff sub (f := fun u => P u z)
  rw [sum_eq_zero hz,add_zero,h.balance z] at eq
  rw [eq,sum_const,nsmul_eq_mul,card,mul_comm] at lt
  obtain ⟨a,ha,hp,stop⟩ := h.starts hi hx
  rw [h.wheel.out_eq hi ha] at lt
  exact (not_lt.mpr (h.before_bound ha hp stop)) lt

end Loads
end
end Triangle
