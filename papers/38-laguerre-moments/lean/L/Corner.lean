module
public import L.Inner
@[expose] public section
noncomputable section
namespace Lag.Cert
open Set

variable {u x t G D R A V : ℝ}

theorem low_x (hu : 0 ≤ u) (hx : x ≤ 10) (ht : 0 ≤ t)
    (hG : |G| ≤ 1/25) (ha : 19/1000*u+94/100*t ≤ A) :
    u*x*t*G^2 ≤ 2*(1/8)*A^2 := by
  have h₁ : G^2 ≤ (1/25:ℝ)^2 := by rw [←sq_abs];gcongr
  have h₂ : u*x*t*G^2 ≤ u*10*t*(1/25)^2 := by
    calc
      _ ≤ u*10*t*G^2 := by gcongr
      _ ≤ _ := by gcongr
  have h₃ : (19/1000*u+94/100*t)^2 ≤ A^2 := by gcongr
  nlinarith [sq_nonneg (19/1000*u-94/100*t),mul_nonneg hu ht]

theorem low_charge (ht : 0 ≤ t) (hA : 0 < A) (hV : 0 < V)
    (hB : A ≤ 12/1000) (hv : A ≤ 4/9*V) :
    (1-2*t)*(1+(1:ℝ)/8)^3*(3/40)*A^2*((1/8+A/(1/8))/2+(2/3)/V) ≤ 4/100*A := by
  have h₁ : A*((1/8+A/(1/8))/2+(2/3)/V) ≤ 1/3 := by
    rw [mul_add,←mul_div_assoc A (2/3) V,←le_sub_iff_add_le',div_le_iff₀ hV]
    have he : A*((1/8+A/(1/8))/2) ≤ 1/100 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right he hV.le]
  have h₂ := mul_le_mul_of_nonneg_left h₁ hA.le
  have h₃ : 0 ≤ ((1/8+A/(1/8))/2+(2/3)/V) := by positivity
  nlinarith only [h₂,hA,mul_nonneg ht (mul_nonneg (sq_nonneg A) h₃)]

theorem low_corner (hu : 0 ≤ u) (hx : x ≤ 10) (ht : t ∈ Icc (0:ℝ) (1/256))
    (hG : |G| ≤ 1/25) (hR : 48/1000 ≤ R) (hD : -(1/1000000) ≤ D)
    (hV : 0 < V) (ha : 19/1000*u+94/100*t < A) (hB : A ≤ 12/1000) (hv : A ≤ 4/9*V) :
    Enough t A (u*x*t*G^2) R (u*D) V := by
  have hA : 0 < A := lt_of_le_of_lt (by have := ht.1;positivity) ha
  refine ⟨hA,hV,Or.inl ⟨by linarith [ht.2],by linarith,1/8,2/3,1/8,
    by norm_num,by norm_num,by norm_num,low_x hu hx ht.1 hG ha.le,by linarith,?_⟩⟩
  apply (low_charge ht.1 hA hV hB hv).trans
  have h : -(1/500000)*u ≤ lower (u*D) := by
    rw [lower,le_min_iff]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hD hu]
  nlinarith [ht.1,mul_le_mul_of_nonneg_right hR hA.le]

theorem high_corner {X : ℝ} (hu : 0 ≤ u) (ht : t ∈ Icc (255/256:ℝ) 1)
    (hR : 25/1000 ≤ R) (hr : R ≤ 26/1000) (hD : -(4/10000) ≤ D)
    (hV : 0 < V) (hA : 0 < A) (hv : 0 ≤ 5/100*A-44/10000*V-1/1000*u) :
    Enough t A X R (u*D) V := by
  have he : 0 ≤ Tangent t R 0 (13/25) := by unfold Tangent;linarith [ht.1]
  have hc : charge t V 0 (13/25) ≤ 44/10000*V := by
    unfold charge
    nlinarith [mul_le_mul_of_nonneg_right ht.2 hV.le]
  refine ⟨hA,hV,Or.inr ⟨by linarith [ht.1],0,13/25,le_rfl,by norm_num,?_,Or.inl he⟩⟩
  have hd : -(1/1000)*u ≤ lower (u*D) := by
    rw [lower,le_min_iff]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hD hu]
  nlinarith [mul_nonneg he hA.le,mul_le_mul_of_nonneg_right hR hA.le]
end Lag.Cert
