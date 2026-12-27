module
public import M.Obstruction
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section
noncomputable section
namespace Modulus
open Equiv

theorem signs (J : Type) [Nontrivial J] : cycleData ℝ J 2 := by
  classical
  obtain ⟨a,b,h⟩ := exists_pair_ne J
  let v := fun j => if j = a then (1 : ℝ) else if j = b then -1 else 0
  refine ⟨-1,Equiv.swap a b,v,?_,by simp,?_,⟨a,by simp [v]⟩,?_⟩
  · intro m h1 h2
    rw [show m = 1 by omega]
    norm_num
  · intro j
    unfold v
    split_ifs <;> simp
  · intro j
    by_cases ha : j = a
    · simp [ha,v,h.symm]
    by_cases hb : j = b
    · simp [hb,v,h.symm]
    simp [swap_apply_of_ne_of_ne ha hb,v,ha,hb]

theorem polygon (q : ℕ) (hq : 0 < q) : cycleData ℂ (Fin q) q := by
  cases q with
  | zero => omega
  | succ n =>
    let ω := Complex.exp (2 * Real.pi * Complex.I / (n+1 : ℕ))
    have h : IsPrimitiveRoot ω (n+1) := Complex.isPrimitiveRoot_exp _ hq.ne'
    have hw := h.norm'_eq_one hq.ne'
    refine ⟨ω,Equiv.addRight 1,fun j => ω^j.val,?_,hw,?_,⟨0,by simp⟩,?_⟩
    · exact fun _ hm ht => h.pow_ne_one_of_pos_of_lt hm.ne' ht
    · intro j
      rw [norm_pow,hw,one_pow]
    · intro j
      change ω^(j+1).val = ω * ω^j.val
      rw [Fin.val_add_one]
      split
      · next he =>
        rw [he,Fin.val_last,← pow_succ',h.pow_eq_one,pow_zero]
      · rw [pow_succ']

theorem real_sharp (p q : ℕ) (hp : 0 < p) (hq : 2 ≤ q) : failsBelow ℝ (Fin p) (Fin q) 2 := by
  let : Nontrivial (Fin q) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  exact obstruction ⟨0,hp⟩ (signs (Fin q))

theorem complex_sharp (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    failsBelow ℂ (Fin p) (Fin q) (max p q) := by
  rcases le_total p q with h|h
  · rw [max_eq_right h]
    exact obstruction ⟨0,hp⟩ (polygon q hq)
  · rw [max_eq_left h]
    apply failsBelow.swap
    exact obstruction ⟨0,hq⟩ (polygon p hp)

end Modulus
