module
public import M.Chord
public import M.Bounds
public import M.Lift

@[expose] public section
noncomputable section
namespace Spectral
open Real
set_option maxHeartbeats 2000000

def energy (s t z : ℝ) := t+c*(s^3-3*s*t+2*z)/(6*s)
def B (m t z : ℝ) := 1-m*P (b z) m/(2*h t z)
def V (m t z : ℝ) := 1-P (b z) m^2/(4*h t z)
def fee (m t z : ℝ) := cost (B m t z) (V m t z)
def dir (z x y w : ℝ) := 2*y+c*(b z*x-y+w)
def mass (t z x y w : ℝ) := dir z x y w/(2*h t z)
def reduced (t z x y w : ℝ) :=
  energy (1-x) (t-2*y+x^2) (z-3*w+3*x*y-x^3)

theorem dir_eq (z x y w : ℝ) :
    dir z x y w = D (b z) x (y-x^2)+c*(w-x^3-2*x*(y-x^2)) := by
  unfold dir D P;ring

theorem loss_eq {t z x y w d τ : ℝ} (hx : x < 1)
    (he : h t z*d = h t z-reduced t z x y w) (hτ : 2*h t z*τ = dir z x y w) :
    (1-x)*(2*h t z)*(d-τ) =
      2*(1-x)*(y-x^2)+c*(1+x)*(b z*x-y+w) := by
  rw [show (1-x)*(2*h t z)*(d-τ) = (1-x)*(2*(h t z*d)-2*h t z*τ) by ring,he,hτ]
  unfold reduced energy h dir b
  have nn := (sub_pos.mpr hx).ne'
  field_simp
  ring

structure Row (m t z : ℝ) : Prop extends Limits m t z where
  mp : 0 < m
  zp : 0 ≤ z
  hh : 0 < h t z
  hp : 2*m ≤ P (b z) m
  tail_sum : (1-m)*P (b z) (1-m) ≥ 2*h t z-m*P (b z) m
  max_le : m*P (b z) m ≤ 2*h t z

structure Moments (m t z x y w : ℝ) : Prop where
  hx : 0 ≤ x
  xm : x ≤ m
  vu : x^2 ≤ y
  wm : x^3+2*x*(y-x^2) ≤ w
  lv : x*(1-m-x)-tail m t ≤ y-x^2
  rem : 0 ≤ b z*x-y+w
  zero : x = 0 → y = 0 ∧ w = 0

variable {m t z x y w : ℝ}

theorem Row.constants (r : Row m t z) :
    0 ≤ B m t z ∧ V m t z < 1 ∧ V m t z ≤ B m t z ∧
    2*h t z*B m t z = 2*h t z-m*P (b z) m ∧
    4*h t z*V m t z = 4*h t z-P (b z) m^2 := by
  have hh := r.hh
  have pp : 0 < P (b z) m := by linarith [r.hp,r.mp]
  unfold B V
  refine ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr r.max_le),
    sub_lt_self _ (by positivity),sub_le_sub_left ?_ _,?_,?_⟩
  · field_simp
    nlinarith [r.hp]
  · field_simp
  · field_simp

theorem Row.bpos (r : Row m t z) : 0 ≤ b z := by
  have h := r.zm.trans (mul_le_mul_of_nonneg_left r.tm r.pos)
  unfold b
  nlinarith [r.le,r.pos]

theorem Moments.mass_id (a : Moments m t z x y w) (r : Row m t z) :
    2*h t z*mass t z x y w = dir z x y w ∧ 0 ≤ mass t z x y w := by
  have hh := r.hh
  unfold mass
  refine ⟨mul_div_cancel₀ _ (by positivity),div_nonneg ?_ (by positivity)⟩
  unfold dir
  exact add_nonneg (mul_nonneg (by norm_num) ((sq_nonneg _).trans a.vu))
    (mul_nonneg (by unfold c;norm_num) a.rem)

theorem Moments.small (a : Moments m t z x y w) (r : Row m t z)
    (pτ : 0 < mass t z x y w) (lt : mass t z x y w < B m t z) :
    0 < x ∧ x ≤ 1-m := by
  have hh := r.hh
  have e := (a.mass_id r).1
  have l : dir z x y w < 2*h t z-m*P (b z) m := by
    linarith only [e,r.constants.2.2.2.1,mul_lt_mul_of_pos_left lt (show 0 < 2*h t z by positivity)]
  have p : 0 < x := by
    rcases a.hx.eq_or_lt with q|q
    · obtain ⟨ey,ew⟩ := a.zero q.symm
      rw [← q,ey,ew] at e pτ
      unfold dir at e
      linarith only [e,mul_pos (show 0 < 2*h t z by positivity) pτ]
    exact q
  refine ⟨p,?_⟩
  by_contra! s
  have v := sub_nonneg.mpr a.vu
  have h := d_mono (le_refl (b z)) p.le v
  have k : 0 ≤ w-x^3-2*x*(y-x^2) := by linarith [a.wm]
  have hl : x*P (b z) x ≤ dir z x y w := by
    rw [dir_eq]
    rw [show D (b z) x 0 = x*P (b z) x by simp [D]] at h
    exact h.trans (le_add_of_nonneg_right (mul_nonneg (by unfold c;norm_num) k))
  have t0 := sub_nonneg.mpr r.le
  have le : (1-m)*P (b z) (1-m) ≤ x*P (b z) x := by
    apply mul_le_mul s.le _ _ p.le
    · unfold P c
      linarith only [s,pow_le_pow_left₀ t0 s.le 2]
    · have bp := r.bpos
      unfold P c
      norm_num
      positivity
  linarith only [r.tail_sum,le,hl,l]

theorem Moments.paid (a : Moments m t z x y w) (r : Row m t z)
    {d τ : ℝ} (et : τ = mass t z x y w) (pt : 0 < τ) (lt : τ < B m t z)
    (pv : 0 < V m t z)
    (ed : (1-x)*(2*h t z)*(d-τ) = 2*(1-x)*(y-x^2)+c*(1+x)*(b z*x-y+w)) :
    ∃ A Q, Price (B m t z) (V m t z) A Q ∧ τ*Q*(B m t z-τ) ≤ d-τ+A*τ := by
  obtain ⟨xp,xs⟩ := a.small r (et ▸ pt) (et ▸ lt)
  have ex : x < 1 := by linarith [r.mp]
  have hh := r.hh
  obtain ⟨hb,_,_,eb,ev⟩ := r.constants
  obtain ⟨A,Q,hq,price,T,Z,u,ht,hz,hZ,hu,uv,hg⟩ :=
    bounds r.toLimits a.hx a.xm xs (sub_nonneg.mpr a.vu) a.lv r.hp hh hb pv.le eb ev
  refine ⟨A,Q,price,?_⟩
  have bz : 0 ≤ b Z := by unfold b;linarith
  have b1 : b Z ≤ b z := by unfold b;linarith
  have b2 : b z ≤ 1/3 := by unfold b;linarith [r.zp]
  have dp := d_pos bz xp hu
  have k : 0 ≤ w-x^3-2*x*(y-x^2) := by linarith [a.wm]
  obtain ⟨ple,hle⟩ := ph_mono ht hz m
  have htau : 2*h t z*τ = D (b z) x (y-x^2)+c*(w-x^3-2*x*(y-x^2)) := by
    rw [et,(a.mass_id r).1,dir_eq]
  have h1 : B m t z ≤ 1 := by
    unfold B
    have pp : 0 ≤ P (b z) m := by linarith [r.hp,r.mp]
    have pm := r.mp
    exact sub_le_self _ (by positivity)
  have h2 : 2*h T Z*(B m t z-τ) ≤ 2*h T Z-m*P (b Z) m-D (b Z) x u := by
    linarith only [eb,htau,mul_le_mul_of_nonneg_left ple r.pos,d_mono b1 a.hx uv,
      mul_nonneg (show 0 ≤ c by unfold c;norm_num) k,
      mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ 1-B m t z+τ by linarith only [h1,pt])]
  have hn := liftND bz b1 b2 xp hu uv k
    (gap_lift (hh.trans_le hle) ex.le dp.le hq h2 hg)
  rw [← htau] at hn
  apply le_of_mul_le_mul_left _ (show 0 < (1-x)*(2*h t z) by
    exact mul_pos (sub_pos.mpr ex) (by positivity))
  unfold N at hn
  linarith only [ed,hn]

theorem Moments.loss (a : Moments m t z x y w) (r : Row m t z) (ex : x < 1) :
    reduced t z x y w ≤ h t z * exp (-fee m t z*mass t z x y w) := by
  let d := (h t z-reduced t z x y w)/h t z
  have e : h t z*d = h t z-reduced t z x y w := mul_div_cancel₀ _ r.hh.ne'
  obtain ⟨et,ht⟩ := a.mass_id r
  have ed := loss_eq ex e et
  have hh := r.hh
  have hh' : 0 < 1-x := sub_pos.mpr ex
  have hd : mass t z x y w ≤ d := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ (show 0 < (1-x)*(2*h t z) by positivity)
    rw [ed]
    have hx := a.hx
    exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr a.vu))
      (mul_nonneg (by unfold c;positivity) a.rem)
  obtain ⟨hb,hv,hvb,_⟩ := r.constants
  have h0 := exp_bound hb hv hvb ht hd (fun pv pt lt => a.paid r rfl pt lt pv ed)
  unfold fee
  linarith only [e,mul_le_mul_of_nonneg_left h0 hh.le]

theorem Row.finish (r : Row m t z) :
    exp (-fee m t z*B m t z) * (4*h t z) ≤ P (b z) m^2 := by
  obtain ⟨hb,hv,hvb,_,ev⟩ := r.constants
  unfold fee
  have hh := r.hh
  linarith only [ev,mul_le_mul_of_nonneg_right (cost_bound hb hv hvb)
    (show 0 ≤ 4*h t z by positivity)]
end Spectral
