module
public import M.Triple

@[expose] public section
noncomputable section
namespace Modulus
open Finset Equiv Real
variable {I : Type} [Fintype I] [LinearOrder I]

theorem exposure_compress {a b c : I} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {y : I → ℝ} (hy : ∀ i, 0 ≤ y i) (ht : ∑ i, y i = 1)
    {p : ℝ} (cap : ∀ i, i ≠ a → y i ≤ p)
    (_low : 1-y a ≤ 2*p) (high : p ≤ 1-y a) :
    exposure y ≤ tri (y a) p (1-y a-p) := by
  let s := univ.erase a
  have hb : b ∈ s := mem_erase.mpr ⟨ab.symm,mem_univ _⟩
  have hc : c ∈ s.erase b := by simp [s,bc.symm,ac.symm]
  have hm : y b + ∑ k ∈ s.erase b, y k = 1 - y a := by
    rw [add_sum_erase s y hb,show s = univ.erase a from rfl,
      sum_erase_eq_sub (mem_univ _),ht]
  obtain ⟨z,hz,ev,total,zb,_,zz⟩ :=
    fill (s.erase b) (notMem_erase _ _) hy (cap b ab.symm)
      (fun i hi => cap i (mem_erase.mp (mem_erase.mp hi).2).1) (high.trans_eq hm.symm)
  have za : z a = y a := zz a ab (by simp [s])
  have hm' : ∑ k ∈ s.erase b, z k = 1-y a-p := by
    rw [sum_erase_eq_sub hb,show s = univ.erase a from rfl,
      sum_erase_eq_sub (mem_univ _),total,ht,za,zb]
  have cap' (i) (h : i ∈ s.erase b) : z i ≤ 1-y a-p :=
    (single_le_sum (fun j _ => hz j) h).trans_eq hm'
  obtain ⟨w,hw,ev',total',wc,_,ww⟩ :=
    fill ((s.erase b).erase c) (notMem_erase _ _) hz (cap' c hc)
      (fun i hi => cap' i (mem_erase.mp hi).2) (by rw [add_sum_erase _ _ hc,hm'])
  have wa : w a = y a := (ww a ac (by simp [s])).trans za
  have wb : w b = p := (ww b bc (by simp)).trans zb
  have hn : ∑ i ∈ (s.erase b).erase c, w i = 0 := by
    rw [sum_erase_eq_sub hc,sum_erase_eq_sub hb,show s = univ.erase a from rfl,
      sum_erase_eq_sub (mem_univ _),total',total,ht,wa,wb,wc,sub_self]
  have hzero (i : I) (ia : i ≠ a) (ib : i ≠ b) (ic : i ≠ c) : w i = 0 := by
    have hi : i ∈ (s.erase b).erase c := by simp [s,ia,ib,ic]
    exact le_antisymm ((single_le_sum (fun j _ => hw j) hi).trans_eq hn) (hw i)
  have h := exposure_three ab ac bc hzero (by rw [wa,wb,wc]; ring)
  rw [wa,wb,wc] at h
  exact (ev.trans ev').trans_eq h

end Modulus
