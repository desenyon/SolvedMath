import Bound

/-! Equivalence between ordinary abundance and abundance for positive
integer weights increasing under inclusion. -/
open Finset
namespace Frankl
variable {X V : Type} [Fintype X] [DecidableEq V]
    {r : X → Finset V} {w : X → ℕ}

theorem stable_sign (hp : ∀ a, 0 < w a) (d : X → ℤ) (hd : ∀ a, d a ^ 2 = 1)
    {n : ℕ} (hn : 0 < n) (sz : total w ^ 2 ≤ 8*(n:ℤ))
    (win : ∀ i : Fin n, 0 ≤ ∑ u : Fin n → X, down (volume w u)*d (u i)) :
    0 ≤ bias w d := by
  by_contra! h
  have b := large_loss w d hp h hd win
  rw [Fintype.card_fin] at b
  have ne : Nonempty X := by
    by_contra! he
    simp [bias] at h
  have pp : 0 < ∑ u : Fin n → X, (volume w u:ℤ) := by
    apply sum_pos _ univ_nonempty
    intro u _
    have q : 0 < volume w u := prod_pos fun i _ => hp (u i)
    omega
  have step : total w ^ 2 - bias w d ^ 2 < 8*(n:ℤ) := by
    have := mul_pos_of_neg_of_neg h h
    rw [sq (bias w d)]
    omega
  apply b.not_gt
  have := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right step pp) (show 0 < (n:ℤ) by omega)
  exact this.trans_eq (by ring)

theorem weighted_of_conjecture (hf : Conjecture) : Weighted := by
  intro V X _ _ r w t m hp
  let n := (total w ^ 2).toNat / 8 + 1
  have hn : 0 < n := Nat.succ_pos _
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨y,h⟩ := all_copies (I := Fin n) hf t m
  exact ⟨y,stable_sign hp (fun a => sign y (r a))
    (fun a => by unfold sign;split <;> decide) hn (by unfold n;omega) h⟩

theorem original_table {F : Finset (Finset V)} (hc : Closed F) (ha : Active F) :
    Table (fun s : ↥F => s.val) := by
  obtain ⟨S,hS,y,hy⟩ := ha
  exact ⟨Subtype.val_injective,fun a b => ⟨⟨_,hc a.property b.property⟩,rfl⟩,
    ⟨S,hS⟩,y,hy⟩

theorem conjecture_of_weighted (h : Weighted) : Conjecture := by
  intro V _ F hc ha
  obtain ⟨y,b⟩ := h V _ _ (fun _ => 1) (original_table hc ha) (fun _ _ _ => le_rfl)
    (fun _ => Nat.zero_lt_one)
  simp only [Nat.cast_one,one_mul] at b
  rw [sum_coe_sort F (sign y),sum_sign] at b
  obtain ⟨S,hS,_⟩ := ha
  have := card_pos.mpr (show F.Nonempty from ⟨S,hS⟩)
  exact ⟨y,by omega,by omega⟩

theorem weighted_iff : Conjecture ↔ Weighted :=
  ⟨weighted_of_conjecture,conjecture_of_weighted⟩

end Frankl
