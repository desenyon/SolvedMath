module
public import L.Normalize
@[expose] public section
noncomputable section
namespace Lag.Cert
open Complex Set

def Enough (t A X R D V : ℝ) :=
  0 < A ∧ 0 < V ∧
  ((2*t ≤ 1 ∧ 0 ≤ R ∧ ∃ r v h, 0 < r ∧ 0 ≤ v ∧ 0 ≤ h ∧ Lower t A X R D V r v h) ∨
    (1 ≤ 2*t ∧ ∃ r u, 0 ≤ r ∧ 0 ≤ u ∧ Upper t A X R D V r u))

theorem Enough.target {t A X R D V : ℝ} {z : ℂ} (h : Enough t A X R D V)
    (ha : z.re=A) (hx : z.im^2=X) : Target t A ‖z‖ R D V := by
  have hm := ha.symm.trans_le (re_le_norm z)
  have he : ‖z‖^2=A^2+X := by rw [←normSq_eq_norm_sq,normSq_apply,←ha,←hx,sq,sq]
  rcases h with ⟨hp,hv,⟨ht,hr,r,w,d,hr',hw,hd,H⟩|⟨ht,r,u,hr,hu,H⟩⟩
  · exact H.prove hp hm he hv ht hr hr' hw hd
  exact H.prove hp hm he hv ht hr hu

def slopeZ (x r : ℝ) (z : CR) := z.b.v + x*(z.b.w + r*z.b.v)
def appraisal (u x t r m V : ℝ) (z : CR) :=
  let y := finish u x t r z
  let A := y.a.v
  let U := y.a.w
  let G := y.b.v
  let E := slopeZ x r y
  let R := u*t*m*G - (U+u*t*m*E)/2
  let T := -m*A - (E-x*m*U)/2
  0 < z.a.v ∧ 0 < (complement x t z).a.v ∧
    Enough t A (u*x*t*G^2) R (u*t*G*T) V

variable {a r b l p m V : ℝ} {z : CR}
theorem appraisal.prove (hm : p/8 = a*m)
    (hz : MarkC b l (raise (sb a r) z) (fabric p l))
    (h : appraisal (a^2) (b^2) (l^2) r m V z) :
    0 < (fabric p l b).re ∧ 0 < (back fabric p l b).re ∧
    Check (productZ fabric p l) (p/8) l b V := by
  let y := finish (a^2) (b^2) (l^2) r z
  let E := slopeZ (b^2) r y
  let G := y.b.v
  let U := y.a.w
  let A := y.a.v
  have ht := complete_mark hz
  have hr : (productZ fabric p l b).re=A := by rw [ht.1,point,posZ_re];rfl
  have hi : (productZ fabric p l b).im=b*l*(a*G) := by rw [ht.1,point,posZ_im];rfl
  have hh : (productZ fabric p l b).im^2=a^2*b^2*l^2*G^2 := by rw [hi];ring
  have he : (speedZ b l (raise (sb a r) y)).im=l*(a*E) := by
    simp only [E,slopeZ,speedZ,raise,sb,posZ_im,D.mul_v,D.mul_w]
    ring
  refine ⟨?_,?_,?_,_,a*G,U,a*E,ht.2,hi,?_,he,?_⟩
  · rw [hz.1,point,posZ_re]; exact h.1
  · rw [(complete_back hz).1,point,posZ_re]; exact h.2.1
  · rw [hr];exact h.2.2.1
  · rw [speedZ,posZ_re];rfl
  rw [hr,hm,realRate,imagRate,
    show l^2*(a*m)*(a*G)-(U+l^2*(a*m)*(a*E))/2 =
      a^2*l^2*m*G-(U+a^2*l^2*m*E)/2 by ring,
    show l^2*(a*G)*(-(a*m)*A-(a*E-b^2*(a*m)*U)/2) =
      a^2*l^2*G*(-m*A-(E-b^2*m*U)/2) by ring]
  exact h.2.2.target hr hh
end Lag.Cert
