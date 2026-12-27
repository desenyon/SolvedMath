module
public import M.Frames
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
@[expose] public section
noncomputable section
namespace Modulus
open Matrix Equiv Finset Sum RCLike
open scoped ComplexConjugate ComplexOrder Topology
variable {𝕜 : Type} [RCLike 𝕜] {I J : Type} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {r : ℕ}

theorem choose_small (K : ℝ) {c α : ℝ} (hc : 0 < c) (ha : α < r) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ K * (t^2)^r < c * (t^2)^α := by
  have hd : 0 < (r : ℝ) - α := sub_pos.mpr ha
  have h : ContinuousAt (fun x : ℝ => K * x ^ ((r : ℝ) - α)) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (.inr hd.le))
  have h0 : K * (0:ℝ)^((r : ℝ) - α) < c := by rwa [Real.zero_rpow hd.ne',mul_zero]
  have ht := h.eventually (gt_mem_nhds h0)
  obtain ⟨x,⟨h1,h2⟩,h3⟩ := ((ht.and (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ))) |>.and self_mem_nhdsWithin).exists
  have hx : 0 < x := h3
  refine ⟨Real.sqrt x,Real.sqrt_pos.mpr hx,Real.sqrt_le_one.mpr h2.le,?_⟩
  rw [Real.sq_sqrt hx.le,← Real.rpow_natCast,← sub_add_cancel (r : ℝ) α,Real.rpow_add hx,
    ← mul_assoc]
  exact mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hx _)

def failsBelow (𝕜 I J : Type) [RCLike 𝕜] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (r : ℕ) : Prop :=
  ∀ α : ℝ, 0 ≤ α → α < r → ∀ c : ℝ, 0 < c →
    ∃ H : Matrix (I ⊕ J) (I ⊕ J) 𝕜, H.PosSemidef ∧ (∀ i, H i i = 1) ∧
      0 < mass (H.submatrix inl inr) ∧ gap H < c * mass (H.submatrix inl inr) ^ α

theorem obstruction (i : I) (h : cycleData 𝕜 J r) : failsBelow 𝕜 I J r := by
  intro α hα hl c hc
  obtain ⟨ω,τ,a,ho,hw,ha,⟨j,hj⟩,he⟩ := h
  obtain ⟨t,ht,h1,h2⟩ := choose_small (Fintype.card (I ⊕ J → Bool) * terms I J) hc hl
  have hm := arc_mass i hj ht.le
  refine ⟨gram (spine I (arc a t)),gram_psd _,arc_unit I ha ht.le h1,
    lt_of_lt_of_le (by positivity) hm,?_⟩
  exact (upper I (arc_phase hw he t) ho ht.le h1 (arc_le ha ht.le)).trans_lt
    (h2.trans_le (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sq_nonneg _) hm hα) hc.le))

theorem failsBelow.swap (h : failsBelow 𝕜 I J r) : failsBelow 𝕜 J I r := by
  intro α ha hl c hc
  obtain ⟨H,hp,hd,hm,he⟩ := h α ha hl c hc
  let e := Equiv.sumComm J I
  let G := H.submatrix e e
  have h0 : mass (G.submatrix inl inr) = mass (H.submatrix inl inr) := by
    unfold mass
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    change ‖H (inr j) (inl i)‖^2 = ‖H (inl i) (inr j)‖^2
    rw [← hp.1.apply (inr j) (inl i),norm_star]
  have h1 : gap G = gap H := by
    unfold gap G
    rw [relabel H e,mul_comm]
    rfl
  exact ⟨G,hp.submatrix e,fun i => hd (e i),h0.symm ▸ hm,by rwa [h1,h0]⟩

end Modulus
