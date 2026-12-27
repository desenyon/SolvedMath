module
public import L.Lift
public import L.Film
@[expose] public section
noncomputable section
namespace Lag.Lift
open Complex Layers Set Filter Topology

theorem exact_run (a x c t j r : ℝ) {δ d : ℂ} (he : d=δ^2+x)
    (hd : d=0 ∨ δ = (a:ℂ)*(c-1)+I*t) :
    view a t δ d true (run (a^2) x c (t^2) j r) = sliceD (2*r) (a*j) (a+δ) := by
  refine (interpret a x c t j r he hd).result.trans ?_
  rw [sliceD,mul_div_cancel_left₀ _ (by norm_num)]
  push_cast;ring

theorem residue (a b c t j r : ℝ) (hb : 0 < b)
    (h : 1 + sliceD (2*r) (a*j) (posZ a b) = 0)
    {δ : ℂ} (hd : δ = (a:ℂ)*(c-1)+I*t) :
    1 + sliceD (2*r) (a*j) (a+δ) = (δ^2+↑(b^2:ℝ))*
      (↑(run (a^2) (b^2) c (t^2) j r).2.1 + I*t*a*(run (a^2) (b^2) c (t^2) j r).2.2) := by
  let y := run (a^2) (b^2) c (t^2) j r
  have hn : (0:ℂ) = (↑b*I)^2 + ↑(b^2:ℝ) := by rw [mul_pow,I_sq,ofReal_pow];ring
  have hi := exact_run a _ c t j r hn (Or.inl rfl)
  rw [posZ,←hi] at h
  have h₁ : 1 + y.1.1 = 0 := by
    simpa [y,view] using congrArg Complex.re h
  have h₂ : a * y.1.2 = 0 := by
    refine (mul_eq_zero.mp (show b*(a*y.1.2)=0 from ?_)).resolve_left hb.ne'
    simpa [y,view,mul_assoc] using congrArg Complex.im h
  rw [←exact_run a (b^2) c t j r rfl (Or.inr hd)]
  change 1 + view a t δ (δ^2+↑(b^2:ℝ)) true y = _
  have he : (1:ℂ)+(y.1.1:ℂ)=0 := by exact_mod_cast h₁
  have hg : (a:ℂ)*y.1.2=0 := by exact_mod_cast h₂
  simp only [view,↓reduceIte,mul_assoc δ,hg,mul_zero,add_zero,←add_assoc,he,zero_add]
  rfl

def residual (a b l j r : ℝ) :=
  run (a^2) (b^2) (1-j/16*b^2*(1-l^2)) ((b*l)^2) j r
def shape (a b l j r : ℝ) :=
  (1+↑(pitch (a*j) b * (a*j/16)*(1-l^2) : ℝ) - I*↑(b*l*(a*j/8))) *
  ((residual a b l j r).2.1 + I*(b*l:ℝ)*a*(residual a b l j r).2.2 : ℂ)

theorem shape_eq (a b l j r : ℝ) (hb : 0 < b)
    (h : 1 + sliceD (2*r) (a*j) (posZ a b) = 0) :
    1 + sliceD (2*r) (a*j) (posZ (a+pitch (a*j) b*(l^2-1)) (b*l)) =
      ↑(b^2*(1-l^2):ℝ) * shape a b l j r := by
  let c := 1-j/16*b^2*(1-l^2)
  let δ := (a:ℂ)*(c-1)+I*↑(b*l)
  have he : posZ (a+pitch (a*j) b*(l^2-1)) (b*l) = ↑a + δ := by
    unfold posZ δ c pitch
    push_cast;ring
  have hh : δ^2+↑(b^2:ℝ) = ↑(b^2*(1-l^2):ℝ) *
      (1+↑(pitch (a*j) b * (a*j/16)*(1-l^2) : ℝ) - I*↑(b*l*(a*j/8))) := by
    unfold δ c pitch
    push_cast;ring_nf;rw [I_sq];ring
  rw [he,residue a b c (b*l) j r hb h rfl,hh,shape,mul_assoc]
  rfl
end Lag.Lift
