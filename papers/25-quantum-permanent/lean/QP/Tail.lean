module
public import QP.Pad
@[expose] public section
noncomputable section
namespace QP
open Matrix Equiv Finset
variable {m : ℕ}

theorem jump_zero (i : Fin (m+6)) : jump 0 i = i.succ := by simp [jump]

theorem jump_inj (b : Fin (m+1+6)) : Function.Injective (jump (n:=m+6) b) :=
  (swap 0 b).injective.comp (Fin.succ_injective _)

theorem jump_end (b : Fin (m+1+6)) (hb : b.val < m+1) (r : Fin 6) :
    jump b (back m r) = back (m+1) r := by
  have h : (back m r).succ ≠ b := by
    intro e
    have he := congrArg Fin.val e
    change m+r.val+1 = b.val at he
    omega
  rw [jump,swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) h]
  apply Fin.ext
  change m+r.val+1 = m+1+r.val
  omega

theorem jump_mask (b : Fin (m+1+6)) (hb : b.val < m+1) (i : Fin (m+6)) :
    mask (m+1) (jump b i) = mask m i := by
  rw [jump,swap_apply_def,ite_eq_right (Fin.succ_ne_zero _)]
  by_cases e : i.succ = b
  · rw [ite_eq_left e]
    have h : i.val+1 < m+1 := by rw [← Fin.val_succ,e]; exact hb
    simp [mask,show i.val < m by omega]
  · rw [ite_eq_right e]
    simp [mask]

theorem jump_inc (b : Fin (m+1+6)) (hb : b.val < m+1) (i : Fin (m+6)) (r : Fin 6) :
    inc (m+1) (jump b i) r = inc m i r := by
  simp only [inc,of_apply,←jump_end b hb,(jump_inj b).eq_iff]

theorem jump_cut (b : Fin (m+1+6)) (hb : b.val < m+1) (a u : Fin (m+6)) :
    cut (m+1) (single a.succ (jump b u) 1) = cut m (single a u 1) := by
  ext i j
  have h0 := jump_end (m:=m) 0 (by simp) i
  rw [jump_zero] at h0
  change single a.succ (jump b u) (1:ℂ) (back (m+1) i) (back (m+1) j) = single a u (1:ℂ) (back m i) (back m j)
  simp only [←h0,←jump_end b hb j,
    single_apply,Fin.succ_inj,(jump_inj b).eq_iff]

theorem tail_tensor (b : Fin (m+1+6)) (hb : b.val < m+1) (a u v w : Fin (m+6)) :
    coeff (pad (m+1)) a.succ (jump b u) (jump 0 v) (jump b w) =
      coeff (pad m) a u v w := by
  have h0 : (0 : Fin (m+1+6)).val < m+1 := by simp
  rw [coeff,coeff,pad_apply,pad_apply,jump_mask b hb,jump_mask 0 h0,jump_cut b hb]
  simp only [jump_inc b hb,jump_inc 0 h0]
  simp only [jump_zero,single_apply,
    Fin.succ_inj,(jump_inj b).eq_iff]

theorem first (b i j : Fin (m+1+6)) :
    coeff (pad (m+1)) 0 b i j = if b.val < m+1 ∧ i = 0 ∧ j = b then 1 else 0 := by
  have h : cut (m+1) (single 0 b 1) = 0 := by
    ext p q
    have he : (0 : Fin (m+1+6)) ≠ back (m+1) p := apart (m:=m+1) 0 p
    change single 0 b (1:ℂ) (back (m+1) p) (back (m+1) q) = 0
    simp [he]
  rw [coeff,pad_apply,h,map_zero]
  by_cases hi : i = 0 <;> by_cases hj : j = b <;>
    simp [hi,hj,Ne.symm,mask]
end QP
