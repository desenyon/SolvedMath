module
public import S.Invert
@[expose] public section
noncomputable section
namespace Four
open Real Set

def origin : UnitSeg := ⟨0,by simp⟩
def endpoint : UnitSeg := ⟨1,by simp⟩
theorem h0 (u : U) : H origin u = 1-u := by simp [H,origin]
theorem h1 (u : U) : H endpoint u = 1 := by
  have hn : 0 < 1-(u:ℝ) := by linarith [u.property.2]
  simp [H,endpoint,hn.ne']

theorem mix3 {a b c : ℝ} (t : UnitSeg) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a+b+c=1) :
    (fun u : U => a*(1-(u:ℝ))+b+c*H t u) ∈ hull H := by
  let w : Fin 3 → ℝ := ![a,b,c]
  let z : Fin 3 → UnitSeg := ![origin,endpoint,t]
  have hw (i : Fin 3) : 0 ≤ w i := by fin_cases i <;> assumption
  have he : ∑ i, w i = 1 := by simpa [Fin.sum_univ_succ,w,add_assoc] using hs
  have hh := (hull_convex H).sum_mem (fun i _ => hw i) he (fun i _ => hull_pt H (z i))
  convert hh using 1
  funext u
  simp [Fin.sum_univ_succ,w,z,h0,h1,add_assoc]

theorem d_mem (v : UnitSeg) : (fun u : U => 1-(v:ℝ)*u) ∈ hull H := by
  convert mix3 (a:=v) (b:=1-v) (c:=0) origin v.property.1
    (sub_nonneg.mpr v.property.2) le_rfl (by ring) using 1
  funext u
  ring

def integr (y v t u : ℝ) :=
  (1-y/2)*((1-u)*(1-v*u))*(1-t*u)⁻¹ + (y/2)*(1+v*u)

theorem integr_mem (y v t : UnitSeg) (h : (v:ℝ) ≤ t) :
    (fun u : U => integr y v t u) ∈ hull H := by
  let q := (v:ℝ)/t
  have he : q*(t:ℝ)=v := by
    rcases t.property.1.eq_or_lt with e|e
    · have hv : (v:ℝ)=0 := by linarith [v.property.1]
      rw [hv,←e,mul_zero]
    exact div_mul_cancel₀ _ e.ne'
  have hl : 0 ≤ q := div_nonneg v.property.1 t.property.1
  have hv := (mul_le_of_le_one_right hl t.property.2)
  rw [he] at hv
  have hq : q ≤ 1 := by
    rcases t.property.1.eq_or_lt with e|e
    · simp [q,←e]
    exact (div_le_one e).mpr h
  let b := (y:ℝ)/2
  have hb : 0 ≤ b := by unfold b;linarith [y.property.1]
  have ha : b ≤ 1-b := by unfold b; linarith [y.property.2]
  have h2 := mul_le_mul ha hv v.property.1 (by linarith)
  convert mix3 (a:=(1-b)*q-b*v) (b:=b*(1+v)) (c:=(1-b)*(1-q)) t
    (sub_nonneg.mpr h2) (mul_nonneg hb (by linarith [v.property.1]))
    (mul_nonneg (by linarith) (sub_nonneg.mpr hq)) (by ring) using 1
  funext u
  unfold integr H b
  have hn := (small_pos t.property u.property).ne'
  rw [mul_comm (t:ℝ) (u:ℝ)] at hn ⊢
  field_simp
  linear_combination (2-(y:ℝ))*(1-(u:ℝ))*u*he

end Four
