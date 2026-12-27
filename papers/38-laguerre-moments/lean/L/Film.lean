module
public import L.Arch
@[expose] public section
noncomputable section
namespace Lag
open Complex Set Filter Topology

abbrev FieldZ := ℝ → ℝ → ℝ → ℂ
abbrev quarter := Icc 0 (Real.pi/2)
abbrev fullPanel (s : ℝ) := spanAt s ×ˢ quarter
abbrev panel (s : ℝ) := coreAt s ×ˢ quarter
def back (L : FieldZ) (p l b : ℝ) := 2 - ↑(b^2*(1-l^2) : ℝ)*L p l b
def productZ (L : FieldZ) (p l b : ℝ) := L p l b * back L p l b
def jet (L : FieldZ) (s p x : ℝ) := L p (Real.sin x) (theta s p)
def handle (s p x : ℝ) := I * Cert.drive (p/8) (Real.sin x) (theta s p)
def stroke (L : FieldZ) (s p x : ℝ) := handle s p x / (jet L s p x).sqrt
def ink (L : FieldZ) (s p x : ℝ) := handle s p x / (jet (productZ L) s p x).sqrt

structure Film (L : FieldZ) : Prop where
  ct : ContinuousOn (fun u : ℝ × ℝ × ℝ => L u.1 u.2.1 u.2.2)
    (Ioo (-1) 1 ×ˢ Icc 0 1 ×ˢ Ioo 0 Real.pi)
  split : ∀ p ∈ Ioo (-1) 1, ∀ l ∈ Icc 0 1, ∀ b ∈ Ioo 0 Real.pi,
    1 + sliceD (altitude p b) p (bow p l b) = ↑(b^2*(1-l^2) : ℝ)*L p l b
  pos : ∀ p ∈ Ioo (-1) 1, ∀ l ∈ Icc 0 1, ∀ b ∈ Ioo 0 Real.pi,
    0 < (L p l b).re ∧ 0 < (back L p l b).re
  test : ∀ p ∈ Ioo (-1) 1, ∀ b ∈ Ioo 0 Real.pi, ∃ v,
    ∀ l ∈ Icc (0:ℝ) 1, Cert.Check (productZ L p l) (p/8) l b (Cert.allowance v l)

theorem panel_sub (s : ℝ) : panel s ⊆ fullPanel s :=
  fun _ h => ⟨core_sub _ h.1,h.2⟩
theorem quarter_le : (0:ℝ) ≤ Real.pi/2 := by positivity

namespace Film
variable {L : FieldZ} (h : Film L) {s p x : ℝ} (hs : s ∈ Ioo 0 4)
include h

theorem prod_pos {p l b : ℝ} (hp : p ∈ Ioo (-1) 1) (hl : l ∈ Icc 0 1)
    (hb : b ∈ Ioo 0 Real.pi) : 0 < (productZ L p l b).re := by
  obtain ⟨_,hv⟩ := h.test p hp b hb
  exact (hv l hl).1

theorem prod_ct : ContinuousOn (fun u : ℝ × ℝ × ℝ => productZ L u.1 u.2.1 u.2.2)
    (Ioo (-1) 1 ×ˢ Icc 0 1 ×ˢ Ioo 0 Real.pi) := by
  exact h.ct.mul (continuousOn_const.sub
    ((show ContinuousOn (fun u : ℝ × ℝ × ℝ => (↑(u.2.2^2*(1-u.2.1^2):ℝ):ℂ)) _ by
        fun_prop).mul h.ct))

theorem balance (hp : p ∈ Ioo (-1) 1) : Cert.Balance (productZ L p) (p/8) := by
  refine ⟨?_,?_,h.test p hp⟩
  · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<8)]
    exact div_le_div_of_nonneg_right (abs_lt.mpr hp).le (by norm_num)
  intro b hb
  have hc := h.prod_ct.comp (f:=fun y => (p,Real.sin y,b)) (s:=quarter)
    (by fun_prop) (fun _ hx => ⟨hp,Cert.sine_mem hx,hb⟩)
  have hd : ContinuousOn (fun y => Cert.drive (p/8) (Real.sin y) b) quarter := by
    unfold Cert.drive;fun_prop
  exact continuous_re.comp_continuousOn (hd.div
    ((differentiableOn_sqrt.continuousOn).comp hc
      (fun _ hx => mem_slitPlane_iff.mpr (Or.inl (h.prod_pos hp (Cert.sine_mem hx) hb))))
    (fun _ hx => Cert.sqrt_nonzero (h.prod_pos hp (Cert.sine_mem hx) hb)))

include hs
theorem jet_eq (hp : p ∈ coreAt s) (hx : x ∈ quarter) :
    1 + sliceD s p (wire s p x) = ↑(theta s p*Real.cos x)^2 * jet L s p x ∧
    1 - sliceD s p (wire s p x) = jet (back L) s p x := by
  have ha := (theta_spec hs (core_sub s hp)).2
  have he := h.split p (boundary_subset hs (core_sub s hp)) _ (Cert.sine_mem hx) _ (theta_mem hs hp)
  rw [ha,←wire_bow] at he
  constructor
  · rw [he,jet,←ofReal_pow,mul_pow,Real.cos_sq' x]
  rw [show (1:ℂ) - sliceD s p (wire s p x) = 2 - (1+sliceD s p (wire s p x)) by ring,he]
  rfl

theorem jet_pos (hp : p ∈ coreAt s) (hx : x ∈ quarter) :
    0 < (jet L s p x).re ∧ 0 < (jet (back L) s p x).re :=
  h.pos p (boundary_subset hs (core_sub s hp)) _ (Cert.sine_mem hx) _ (theta_mem hs hp)

theorem valid (hp : p ∈ spanAt s) (hx : x ∈ quarter) : Valid s p (wire s p x) := by
  have ht := theta_spec hs hp
  have hi : (wire s p x).im ∈ Ico 0 Real.pi := by
    rw [wire_bow,bow,posZ_im]
    exact ⟨mul_nonneg ht.1.1 (Cert.sine_mem hx).1,
      (mul_le_of_le_one_right ht.1.1 (Cert.sine_mem hx).2).trans_lt (theta_lt hs hp)⟩
  suffices 0 ≤ (1+sliceD s p (wire s p x)).re ∧ 0 < (1-sliceD s p (wire s p x)).re from ⟨hi,this.1,this.2⟩
  by_cases hc : p ∈ coreAt s
  · obtain ⟨ha,hb⟩ := h.jet_eq hs hc hx
    obtain ⟨hl,hr⟩ := h.jet_pos hs hc hx
    rw [ha,hb,←ofReal_pow,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    exact ⟨mul_nonneg (sq_nonneg _) hl.le,hr⟩
  have he : wire s p x = endpoint s p := by simp [wire,arch,pitch,theta_end hs hp hc]
  rw [he,end_null hs hp,show sliceD s p (endpoint s p) = -1 by
    linear_combination end_null hs hp]
  norm_num
end Film
end Lag
