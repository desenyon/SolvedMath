module
public import L.Verify
@[expose] public section
noncomputable section
namespace Lag.Pack
open Cert Layers Lift Divided Ball Set

def xBox (b : Box) : DB := ⟨b,num 2⟩
def ub (a b : Box) : DB := ⟨a,num 2*a*mer a b⟩

def InputSpec (s : ℕ → ℝ) (a b e : Box) (u x t : ℝ) :=
  let p := inputs a b e
  Dual s p.1 (uc u x) ∧ Dual s p.2.1 (jc u x) ∧ Dual s p.2.2.1 (cc u x t) ∧
  Dual s p.2.2.2 (rc u x) ∧ Rep s (dd (ub a b) (xBox b) true 0 12).1.v (sine u x) ∧
  Rep s (mer a b) (rho u x) ∧
  quadBound (uc u x) (xb x) (cc u x t) (xb x * D.fix t) (jc u x) (rc u x)

variable {s : ℕ → ℝ} (hs : Model keep s) {a b e : Box} {u x t : ℝ}
  (ha : Rep s a u) (hb : Rep s b x) (he : Rep s e t)
  (hu : |u| ≤ 9) (hx : |x| ≤ 10) (ht : |t| ≤ 1)
include hs

theorem short_bound {A B C Y : DB}
    (hm : Dual s A (uc u x)) (hj : Dual s B (jc u x))
    (hc : Dual s C (cc u x t)) (hy : Dual s Y (rc u x))
    (hu : |u| ≤ 9) (hx : |x| ≤ 10) (ht : |t| ≤ 1)
    (h : (under A.w 4 && short A B C Y) = true) :
    quadBound (uc u x) (xb x) (cc u x t) (xb x * D.fix t) (jc u x) (rc u x) := by
  simp only [short,Bool.and_eq_true_iff] at h
  rcases h with ⟨h₁,⟨⟨⟨⟨⟨⟨⟨h₂,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩,h₈⟩,h₉⟩⟩
  have hf := hm.mul hs hc
  have hu' := rep_under hs hm.2 h₁
  norm_num at hu'
  refine ⟨⟨hu,hx,?_,?_,?_⟩,⟨hu'.trans (by norm_num),?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · simpa using rep_under hs hc.1 h₂
  · simp only [D.mul_v,xb,D.fix_v,abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) ht).trans hx
  · have hr := rep_under hs (hf.1.add hf.1) h₃
    rw [←two_mul,abs_mul] at hr
    norm_num at hr
    rw [abs_mul]
    linarith
  · norm_num [xb]
  · simpa using rep_under hs hc.2 h₄
  · simp only [D.mul_w,xb,D.fix_v,D.fix_w,mul_zero,add_zero,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ht).trans (by norm_num)
  · simpa only [Nat.cast_ofNat] using rep_under hs hf.2 h₅
  · simpa only [Nat.cast_ofNat] using rep_under hs hj.1 h₆
  · simpa only [Nat.cast_ofNat] using rep_under hs hj.2 h₇
  · simpa only [Nat.cast_ofNat] using rep_under hs hy.1 h₈
  · simpa only [Nat.cast_ofNat] using rep_under hs hy.2 h₉

include ha hb he hu hx ht
set_option maxHeartbeats 700000 in
theorem verify_inputs (h : screen a b e = true) : InputSpec s a b e u x t := by
  unfold screen at h
  dsimp only [inputs] at h
  unfold InputSpec
  dsimp only [inputs,ub,xBox]
  have hr := mer_rep hs ha hb hu hx
  have hU : Dual s (ub a b) (uc u x) := ⟨ha,((two_rep hs).mul hs ha).mul hs hr⟩
  have hX : Dual s (xBox b) (xb x) := ⟨hb,two_rep hs⟩
  have hg : Good (uc u x) (xb x) := by
    have hh : under (num 2*a*mer a b) 4 = true := (Bool.and_eq_true_iff.mp h).1
    refine ⟨hu,hx,?_,by norm_num [xb]⟩
    simpa only [Nat.cast_ofNat] using rep_under hs hU.2 hh
  unfold ub at hU
  unfold xBox at hX
  obtain ⟨hC,hS,hD⟩ := dd_factors hs hU hX hg
  have hj := (hD.div hs hC).1
  let j := ((dd ⟨a,num 2*a*mer a b⟩ ⟨b,num 2⟩ true 0 12).2/(dd ⟨a,num 2*a*mer a b⟩ ⟨b,num 2⟩ false 0 12).2).v
  have hJ : Dual s ⟨j,-j*mer a b⟩ (jc u x) := ⟨hj,(rep_neg hs hj).mul hs hr⟩
  have hc := (Dual.fix hs (one_rep hs)).sub
    ((kilo hs hJ).mul hs (hX.scaleRight hs ((one_rep hs).sub he)))
  have hy := hS.div hs hC
  refine ⟨hU,hJ,hc,hy,hS.1,hr,?_⟩
  exact short_bound hs hU hJ hc hy hu hx ht h

end Lag.Pack
