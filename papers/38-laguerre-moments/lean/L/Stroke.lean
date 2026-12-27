module
public import L.Film
@[expose] public section
noncomputable section
namespace Lag
open Complex Set Filter Topology

theorem prod_sqrt {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    (a*b).sqrt = a.sqrt * b.sqrt := by
  have h {u : ℂ} (hu : 0 < u.re) : |u.sqrt.im| < u.sqrt.re := by
    apply (sq_lt_sq₀ (abs_nonneg _) (Cert.sqrt_re_pos hu).le).mp
    rw [sq_abs,sq,sq]
    linarith [(Cert.sqrt_components u).1]
  apply sqrt_unique
  · rw [mul_pow,Cert.sqrt_square,Cert.sqrt_square]
  rw [mul_re]
  apply sub_pos.mpr
  apply (le_abs_self _).trans_lt
  rw [abs_mul]
  exact mul_lt_mul_of_nonneg_of_pos (h ha) (h hb).le (abs_nonneg _) (Cert.sqrt_re_pos hb)

theorem ink_im (L : FieldZ) (s p x : ℝ) :
    (ink L s p x).im =
      Cert.reading (productZ L p) (p/8) (theta s p) x := by
  unfold ink handle jet Cert.reading Cert.gain Cert.flow
  rw [mul_div_assoc,I_mul_im]

namespace Film
variable {L : FieldZ} (h : Film L) {s p x : ℝ} (hs : s ∈ Ioo 0 4)
include h hs

theorem strokes :
    ContinuousOn (Function.uncurry (stroke L s)) (panel s) ∧
    ContinuousOn (Function.uncurry (ink L s)) (panel s) := by
  let f := fun q : ℝ × ℝ => (q.1,Real.sin q.2,theta s q.1)
  have ht := (theta_ct hs).mono (core_sub s)
  have hf : ContinuousOn f (panel s) := by
    unfold f;fun_prop (disch:=exact fun _ h => h.1)
  have hm : MapsTo f (panel s) (Ioo (-1) 1 ×ˢ Icc 0 1 ×ˢ Ioo 0 Real.pi) :=
    fun _ h => ⟨boundary_subset hs (core_sub _ h.1),Cert.sine_mem h.2,theta_mem hs h.1⟩
  have hh : ContinuousOn (Function.uncurry (handle s)) (panel s) := by
    unfold Function.uncurry handle Cert.drive;fun_prop (disch:=first | exact fun _ h => h.1 | intros;norm_num)
  have hd {G : FieldZ} (hg : ContinuousOn (Function.uncurry (jet G s)) (panel s))
      (hp : ∀ u ∈ panel s, 0 < (jet G s u.1 u.2).re) :
      ContinuousOn (fun u => handle s u.1 u.2 / (jet G s u.1 u.2).sqrt) (panel s) :=
    hh.div (differentiableOn_sqrt.continuousOn.comp hg
      (fun _ h => mem_slitPlane_iff.mpr (Or.inl (hp _ h)))) (fun _ h => Cert.sqrt_nonzero (hp _ h))
  exact ⟨hd (G:=L) (h.ct.comp hf hm) (fun _ hu => (h.jet_pos hs hu.1 hu.2).1),
    hd (G:=productZ L) (h.prod_ct.comp hf hm) (fun _ hu =>
      h.prod_pos (hm hu).1 (hm hu).2.1 (hm hu).2.2)⟩

theorem rate_ct : ContinuousOn (Cert.rate (productZ L) s) (coreAt s) := by
  have hc := continuous_im.comp_continuousOn (h.strokes hs).2
  have h₁ : ContinuousOn (Function.uncurry (fun p =>
      Cert.reading (productZ L p) (p/8) (theta s p))) (panel s) :=
    hc.congr fun _ _ => (ink_im _ _ _ _).symm
  exact (param_ct quarter_le h₁).div_const _

theorem stroke_eq (hp : p ∈ coreAt s) (hx : x ∈ Ioo 0 (Real.pi/2)) :
    (wire s p x).im ∈ Ioo 0 Real.pi ∧ 0 < (1+sliceD s p (wire s p x)).re ∧
    speed s p x / light s p (wire s p x) = stroke L s p x := by
  have hv := h.valid hs (core_sub s hp) (Ioo_subset_Icc_self hx)
  have hb := (theta_mem hs hp).1
  have ht := mul_pos hb (Real.cos_pos_of_mem_Ioo (x:=x)
    ⟨by linarith [Real.pi_pos,hx.1],hx.2⟩)
  have hj := (h.jet_eq hs hp (Ioo_subset_Icc_self hx)).1
  have hl := (h.jet_pos hs hp (Ioo_subset_Icc_self hx)).1
  refine ⟨⟨?_,hv.strip.2⟩,?_,?_⟩
  · rw [wire_bow,bow,posZ_im]
    exact mul_pos hb (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2,Real.pi_pos]))
  · rw [hj,←ofReal_pow,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    exact mul_pos (sq_pos_of_pos ht) hl
  have he : light s p (wire s p x) = ↑(theta s p*Real.cos x)*(jet L s p x).sqrt := by
    apply sqrt_unique
    · rw [mul_pow,Cert.sqrt_square,hj]
    rw [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    exact mul_pos ht (Cert.sqrt_re_pos hl)
  rw [he,speed_drive,mul_assoc,mul_div_mul_left _ _ (ofReal_ne_zero.mpr ht.ne')]
  rfl

theorem stroke_ink (n : ℕ) (hp : p ∈ coreAt s) (hx : x ∈ quarter) :
    stroke L s p x * factorD n s p (wire s p x) = (p:ℂ)^n * ink L s p x := by
  obtain ⟨hl,hr⟩ := h.jet_pos hs hp hx
  have he : jet (productZ L) s p x = jet L s p x * jet (back L) s p x := rfl
  rw [stroke,ink,factorD,(h.jet_eq hs hp hx).2,he,prod_sqrt hl hr]
  ring
end Film
end Lag
