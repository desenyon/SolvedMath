module
public import C.Bridge
@[expose] public section
noncomputable section
namespace Chir
open Finset Equiv Matrix
def revLow (i : Fin 14) : Fin 14 :=
  if i.val = 0 then 9 else if i.val = 1 then 5 else if i.val = 2 then 10 else
  if i.val = 3 then 6 else if i.val = 4 then 11 else if i.val = 5 then 1 else
  if i.val = 6 then 3 else if i.val = 7 then 7 else if i.val = 8 then 12 else
  if i.val = 9 then 0 else if i.val = 10 then 2 else if i.val = 11 then 4 else
  if i.val = 12 then 8 else 13

def revUp (i : Fin 11) : Fin 11 :=
  if h : i.val < 4 then ⟨i.val+4,by omega⟩ else
    if i.val < 8 then ⟨i.val-4,by omega⟩ else i

def swapP : Perm Point := Equiv.prodComm _ _

theorem term_swap (w : Point → Bool) :
    term board (w ∘ swapP) = term board w := by
  unfold term
  congr 1
  · exact Equiv.prod_comp swapP (fun j => sgn (w j))
  · refine Fintype.prod_equiv swapP _ _ fun i => Fintype.sum_equiv swapP _ _ fun j => ?_
    simp [board,swapP,kroneckerMap_apply,mul_comm]

theorem term_neg (w : Point → Bool) :
    term board (fun j => !(w j)) = term board w := by
  simp only [term,sgn_flip,mul_neg,sum_neg_distrib,prod_neg,card_univ,
    show Fintype.card Point = 25 by simp [Point]]
  ring

theorem swap_piece (v : Bits 11) : piece (v ∘ revUp) = piece v := by
  have r : Function.Involutive revLow := by exact (by decide : ∀ i, revLow (revLow i) = i)
  have a : ∀ i, swapP (slots (.inl i)) = slots (.inl (revLow i)) := by
    exact (by decide +kernel : ∀ i, swapP (pLow i) = pLow (revLow i))
  have b : ∀ i, swapP (slots (.inr i)) = slots (.inr (revUp i)) := by
    exact (by decide +kernel : ∀ i, swapP (pUp i) = pUp (revUp i))
  symm
  apply Fintype.sum_equiv (Equiv.arrowCongr r.toPerm (Equiv.refl Bool))
  intro u
  change term board (joined (u,v)) = term board (joined (u ∘ revLow,v ∘ revUp))
  rw [←term_swap]
  apply congrArg (term board)
  funext j
  obtain ⟨i,rfl⟩ := slots.surjective j
  cases i <;> simp only [Function.comp_apply,a,b,joined_slot,Sum.elim_inl,Sum.elim_inr]

theorem neg_piece (v : Bits 11) : piece (fun j => !(v j)) = piece v := by
  let e : Perm (Bits 14) := Function.Involutive.toPerm (fun u i => !(u i))
    (by intro u; funext i; simp)
  symm
  apply Fintype.sum_equiv e
  intro u
  rw [←term_neg]
  apply congrArg (term board)
  funext j
  obtain ⟨i,rfl⟩ := slots.surjective j
  rw [joined_slot,joined_slot]
  cases i <;> rfl

def enumBits : Fin 2048 ≃ Bits 11 :=
  Equiv.ofBijective (fun i => decode i.val) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [Bits]⟩
    intro i j h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 11
    · exact congrFun h ⟨k,hk⟩
    have b : 2048 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0<2) (le_of_not_gt hk)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le i.isLt b),Nat.testBit_lt_two_pow (lt_of_lt_of_le j.isLt b)])

theorem all_bits : (2:ℤ)^25 * board.permanent = ∑ k ∈ range 2048, piece (decode k) := by
  rw [board_eq,←Equiv.sum_comp enumBits,←Fin.sum_univ_eq_sum_range]
  rfl

end Chir
