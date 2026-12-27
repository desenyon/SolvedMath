module
public import M.Flow
public import M.Max
@[expose] public section
noncomputable section
namespace Bethe
open Matrix Finset Function Spectral
open scoped ComplexOrder
set_option maxHeartbeats 1800000
variable {I : Type*} [Fintype I] [DecidableEq I] {A : I → Sq I} {Q : Sq I}

theorem disc_star (A : I → Sq I) : disc (fun i => (A i)ᴴ) = star (disc A) := by
  rw [← disc_tr]
  simp [disc,signC,star_sum,star_prod]

theorem disc_real (p : ∀ i, (A i).PosSemidef) : ((disc A).re:ℂ) = disc A := by
  apply Complex.conj_eq_iff_re.mp
  change star (disc A) = _
  rw [← disc_star,show (fun i => (A i)ᴴ) = A from funext fun i => (p i).isHermitian.eq]

theorem slot_star (p : ∀ i, (A i).PosSemidef) (i : I) (M : Sq I) :
    slot A i Mᴴ = star (slot A i M) := by
  rw [slot_eq,slot_eq,← disc_star]
  congr 1
  funext j
  by_cases e : j = i
  · simp [e]
  rw [update_of_ne e,update_of_ne e,(p j).isHermitian.eq]

theorem slot_move (p : ∀ i, (A i).PosSemidef) (i : I) (q : Axis Q) (r : ℝ) :
    (slot A i (move (A i) Q r)).re =
    (disc A).re+r*(2*(slot A i (A i*Q)).re)+r^2*(slot A i (Q*A i*Q)).re := by
  have h := slot_star p i (A i*Q)
  rw [conjTranspose_mul,q.symm,(p i).isHermitian.eq] at h
  rw [move_eq,map_add,map_add,map_smul,map_smul,map_add,h,slot_self,← Complex.ofReal_pow]
  simp [-Complex.ofReal_pow,two_mul]

theorem slot_move_deriv (p : ∀ i, (A i).PosSemidef) (i : I) (q : Axis Q) :
    HasDerivAt (fun r => (slot A i (move (A i) Q r)).re)
      (2*(slot A i (A i*Q)).re) 0 := by
  simp_rw [slot_move p i q]
  have z := hasDerivAt_id' (0:ℝ)
  convert ((z.mul_const (2*(slot A i (A i*Q)).re)).const_add (disc A).re).add
    ((z.pow 2).mul_const (slot A i (Q*A i*Q)).re) using 1
  norm_num

theorem Peak.stationary (p : Peak A) (ne : (disc A).re ≠ 0) (i : I) (q : Axis Q) :
    (slot A i (A i*Q)).re = (disc A).re*tau (A i) Q := by
  let f (r : ℝ) := (slot A i (move (A i) Q r)).re^2*F (A i) -
    (disc A).re^2*F (move (A i) Q r)
  have e : move (A i) Q 0 = A i := by simp [move,shift]
  have m : IsLocalMax f 0 := by
    refine (show IsMaxOn f Set.univ 0 from ?_).isLocalMax (by simp)
    intro r _
    unfold f
    rw [e,slot_self,sub_self]
    exact sub_nonpos.mpr (p.vary i (q.moved (p.state i).1 r))
  have h := m.hasDerivAt_eq_zero
    ((((slot_move_deriv (fun j => (p.state j).1) i q).pow 2).mul_const (F (A i))).sub
      ((q.F_deriv (p.state i)).const_mul ((disc A).re^2)))
  rw [e,slot_self] at h
  norm_num at h
  apply mul_left_cancel₀ (mul_ne_zero ne (p.state i).F_pos.ne')
  linarith only [h]

theorem Peak.frame (p : Peak A) (ne : (disc A).re ≠ 0) (q : Axis Q) :
    ∑ j, tau (A j) Q = 1 := by
  apply mul_left_cancel₀ ne
  rw [mul_sum,mul_one]
  simp_rw [← p.stationary ne _ q]
  obtain ⟨U,i,u,rfl⟩ := q
  rw [← Complex.re_sum,slot_frame A u i]

theorem Peak.eig (p : Peak A) (ne : (disc A).re ≠ 0)
    (i : I) {U : Sq I} (u : Orth U) {a : I → ℝ} (e : A i = rep U a)
    (k : I) (hk : 0 < a k) :
    (slot A i (proj (U.col k))).re*(2*F (A i)) =
    (disc A).re*P (b (t3 a)) (a k) := by
  have h := p.stationary ne i (u.axis k)
  rw [e,u.eig,map_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,u.tau_own,B,sub_sub_cancel] at h
  have f := (p.state i).F_eq
  rw [e,u.rt_pow,u.rt_pow] at f
  rw [e,f]
  have g : 0 < Spectral.h (t2 a) (t3 a) := f ▸ (e ▸ (p.state i).F_pos)
  rw [← mul_div_assoc,eq_div_iff (show 2*Spectral.h (t2 a) (t3 a) ≠ 0 by positivity)] at h
  apply mul_left_cancel₀ hk.ne'
  unfold t2 t3 at *
  linarith only [h]
end Bethe
