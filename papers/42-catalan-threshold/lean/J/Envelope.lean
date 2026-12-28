module
public import J.Base

@[expose] public section
noncomputable section
namespace Web
open Real Set

theorem between {x y : ℝ} (hx : x ∈ zone) (hy : y ∈ zone) : Icc x y ⊆ zone :=
  fun _ h => ⟨hx.1.trans_le h.1, h.2.trans_lt hy.2⟩

theorem roll {u v : ℝ → ℝ} (hd : ∀ x ∈ zone, HasDerivAt u (v x) x)
    {a b : ℝ} (ha : a ∈ zone) (hb : b ∈ zone) (hlt : a < b) (he : u a = u b) :
    ∃ x ∈ zone, a < x ∧ x < b ∧ v x = 0 := by
  obtain ⟨x,hx,h⟩ := exists_hasDerivAt_eq_zero (f' := v) hlt
    (fun i hi => (hd i (between ha hb hi)).continuousAt.continuousWithinAt)
    he (fun i hi => hd i (between ha hb (Ioo_subset_Icc_self hi)))
  exact ⟨x,between ha hb (Ioo_subset_Icc_self hx),hx.1,hx.2,h⟩

theorem no_three {v w : ℝ → ℝ} (hd : ∀ x ∈ zone, HasDerivAt v (w x) x)
    (dec : StrictAntiOn w zone) {a b d : ℝ}
    (ha : a ∈ zone) (hb : b ∈ zone) (hc : d ∈ zone)
    (hab : a < b) (hbc : b < d) (hea : v a = 0) (heb : v b = 0) (hec : v d = 0) : False := by
  obtain ⟨x,hx,_,hxb,ex⟩ := roll hd ha hb hab (hea.trans heb.symm)
  obtain ⟨y,hy,hby,_,ey⟩ := roll hd hb hc hbc (heb.trans hec.symm)
  have h := dec hx hy (hxb.trans hby)
  rw [ex,ey] at h
  exact lt_irrefl _ h

theorem envelope {b : ℝ} (hb : 0 < b) (hl : b < 1/2) : H b ≤ c*b*(1-2*b) := by
  by_contra! hz
  have hq : H (1/4) = c*(1/4)*(1-2*(1/4)) := by unfold c; ring
  have hn : b ≠ 1/4 := by rintro rfl; exact hz.ne hq.symm
  let t := (H b - c*b*(1-2*b))/(b*(b-1/4)^2)
  have ht : 0 < t := div_pos (sub_pos.mpr hz) (mul_pos hb (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)))
  let u := fun x => H x - c*x*(1-2*x) - t*x*(x-1/4)^2
  let v := fun x => f x - c*(1-4*x) - t*(x-1/4)*(3*x-1/4)
  let w := fun x => slope x + 4*c - t*(6*x-1)
  have du (x : ℝ) (hx : x ∈ zone) : HasDerivAt u (v x) x := by
    have i := hasDerivAt_id' x
    convert ((dH hx).sub ((i.const_mul c).mul ((i.const_mul 2).const_sub 1))).sub
      ((i.const_mul t).mul ((i.sub_const (1/4)).pow 2)) using 1
    · simp only [v,Pi.pow_apply]; ring
  have dv (x : ℝ) (hx : x ∈ zone) : HasDerivAt v (w x) x := by
    have i := hasDerivAt_id' x
    convert ((df hx).sub (((i.const_mul 4).const_sub 1).const_mul c)).sub
      (((i.sub_const (1/4)).const_mul t).mul ((i.const_mul 3).sub_const (1/4))) using 1
    · unfold w; ring
  have hw : StrictAntiOn w zone := by
    intro x hx y hy h
    unfold w
    nlinarith [decreasing hx hy h]
  have e0 : u 0 = 0 := by simp [u,H]
  have eq : u (1/4) = 0 := by unfold u; rw [hq]; ring
  have eb : u b = 0 := by
    change H b - c*b*(1-2*b) - t*b*(b-1/4)^2 = 0
    rw [mul_assoc t,div_mul_cancel₀ _ (mul_pos hb
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))).ne',sub_self]
  have vq : v (1/4) = 0 := by unfold v; rw [f_quarter]; ring
  have h := quarter_mem
  have m : b ∈ zone := ⟨by linarith,hl⟩
  rcases hn.lt_or_gt with hl'|hl'
  · obtain ⟨x,hx,_,hxb,ex⟩ := roll du zero_mem m hb (e0.trans eb.symm)
    obtain ⟨y,hy,hby,hyq,ey⟩ := roll du m h hl' (eb.trans eq.symm)
    exact no_three dv hw hx hy h (hxb.trans hby) hyq ex ey vq
  · obtain ⟨x,hx,_,hxq,ex⟩ := roll du zero_mem h (by norm_num) (e0.trans eq.symm)
    obtain ⟨y,hy,hqy,_,ey⟩ := roll du h m hl' (eq.trans eb.symm)
    exact no_three dv hw hx h hy hxq hqy ex vq ey
