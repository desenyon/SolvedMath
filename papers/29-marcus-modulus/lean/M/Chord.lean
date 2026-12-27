module
public import M.Envelope

@[expose] public section
noncomputable section
namespace Modulus
open Real

def curve (m a : ℝ) := tri (1-m) ((m+a)/2) ((m-a)/2)

theorem mix {l r z : ℝ} (h : l ≤ z) (h' : z ≤ r) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v=1 ∧ z=u*l+v*r := by
  rcases (h.trans h').eq_or_lt with e|e
  · exact ⟨1,0,by norm_num,by norm_num,by norm_num,by linarith⟩
  refine ⟨(r-z)/(r-l),(z-l)/(r-l),div_nonneg (by linarith) (by linarith),
    div_nonneg (by linarith) (by linarith),?_,?_⟩
  · field_simp;ring
  · field_simp;ring

theorem curve_chord {l r p q m a u v : ℝ}
    (hl : l ≤ 1) (hr : r ≤ 1) (hp : -l ≤ p) (hp' : p ≤ l) (hq : -r ≤ q) (hq' : q ≤ r)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1)
    (he : m=u*l+v*r) (ha : a=u*p+v*q) :
    curve m a ≤ u * curve l p + v * curve r q := by
  have line (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z = u*x+v*y) :
      xl z ≤ u*xl x + v*xl y := hz.symm ▸ xl_chord hx hy hu hv hs
  have a1 := line (1-l) (1-r) (1-m) (by linarith) (by linarith) (by linarith)
  have a2 := line ((l+p)/2) ((r+q)/2) ((m+a)/2) (by linarith) (by linarith) (by linarith)
  have a3 := line ((l-p)/2) ((r-q)/2) ((m-a)/2) (by linarith) (by linarith) (by linarith)
  have a4 := line (1-l+(l+p)/2) (1-r+(r+q)/2) (1-m+(m+a)/2)
    (by linarith) (by linarith) (by linarith)
  have a5 := line (1-l+(l-p)/2) (1-r+(r-q)/2) (1-m+(m-a)/2)
    (by linarith) (by linarith) (by linarith)
  have a6 := line ((l+p)/2+(l-p)/2) ((r+q)/2+(r-q)/2) ((m+a)/2+(m-a)/2)
    (by linarith) (by linarith) (by linarith)
  unfold curve tri
  linarith only [a1,a2,a3,a4,a5,a6]

theorem curve_increasing {m a b : ℝ} (hm : m ≤ 1) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ m) : curve m a ≤ curve m b := by
  obtain ⟨u,v,hu,hv,hs,he⟩ := mix (show -b ≤ a by linarith) hab
  have e : curve m (-b) = curve m b := by
    unfold curve tri
    rw [sub_neg_eq_add,←sub_eq_add_neg,add_comm ((m-b)/2) ((m+b)/2)]
    ring
  have h := curve_chord hm hm (neg_le_neg hb) (by linarith) (by linarith) hb hu hv hs
    (show m=u*m+v*m by rw [←add_mul,hs,one_mul]) he
  rw [e,←add_mul,hs,one_mul] at h
  exact h

def meets (m a c : ℝ) := ∀ r : ℝ, 0 < r → m*log r + entropy2 m + curve m a - c < lower r

theorem meets_mono {m a b c d : ℝ} (hm : m ≤ 1) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ m) (hc : c ≤ d) (h : meets m b c) : meets m a d := by
  intro r hr
  linarith [curve_increasing hm ha hab hb,h r hr]

theorem meets_between {m a b z c d e : ℝ} (hm : m ≤ 1) (ha : 0 ≤ a)
    (haz : a ≤ z) (hzb : z ≤ b) (hb : b ≤ m) (left : meets m a c) (right : meets m b d)
    (he : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u+v=1 → z=u*a+v*b → u*c+v*d ≤ e) :
    meets m z e := by
  obtain ⟨u,v,hu,hv,hs,hz⟩ := mix haz hzb
  have h := curve_chord hm hm (by linarith) (by linarith) (by linarith) hb hu hv hs
    (show m=u*m+v*m by rw [←add_mul,hs,one_mul]) hz
  intro r hr
  have hf := he u v hu hv hs hz
  by_contra! hg
  have ea : lower r - (m*log r+entropy2 m+curve m a-c) > 0 := sub_pos.mpr (left r hr)
  have eb : lower r - (m*log r+entropy2 m+curve m b-d) > 0 := sub_pos.mpr (right r hr)
  have w' := mul_nonneg hv eb.le
  have aux := congrArg (fun t => t*(lower r-(m*log r+entropy2 m))) hs
  rcases hu.eq_or_lt with h0|h0
  · have h1 : v = 1 := by linarith
    subst u v
    linarith [right r hr]
  · linarith only [mul_pos h0 ea,w',aux,hf,h,hg]

end Modulus
