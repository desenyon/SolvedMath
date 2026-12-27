module
public import M.Price
public import M.Box0l
public import M.Box0r
public import M.Box1l
public import M.Box1r
public import M.Box2
public import M.Box3

@[expose] public section
noncomputable section
namespace Spectral
set_option maxHeartbeats 1500000

theorem seg {a b x : ℝ} (l : a ≤ x) (r : x ≤ b) :
    ∃ u : ℝ, 0 ≤ u ∧ 0 ≤ 1-u ∧ x = a + (b-a)*u := by
  rcases (l.trans r).eq_or_lt with h|h
  · exact ⟨0, le_rfl, by norm_num, by linarith⟩
  have p := sub_pos.mpr h
  exact ⟨_,div_nonneg (sub_nonneg.mpr l) p.le,
    sub_nonneg.mpr ((div_le_one p).mpr (by linarith)),
    by rw [mul_div_cancel₀ _ p.ne']; ring⟩

theorem halves {f : ℝ → ℝ} {x t : ℝ} (hx : 0 ≤ x) (ht : x ≤ t)
    (a : ∀ u : ℝ, 0 ≤ u → 0 ≤ 1-u → 0 ≤ f (t*(4*u/5)))
    (b : ∀ u : ℝ, 0 ≤ u → 0 ≤ 1-u → 0 ≤ f (t*((4+u)/5))) :
    0 ≤ f x := by
  obtain ⟨u,h,k,e⟩ := seg hx ht
  rcases le_total u (4/5) with s|s
  · have hh := a (5*u/4) (by linarith) (by linarith)
    rwa [show t*(4*(5*u/4)/5) = x by linarith] at hh
  · have hh := b (5*u-4) (by linarith) (by linarith)
    rwa [show t*((4+(5*u-4))/5) = x by linarith] at hh

theorem g0_bound {m x : ℝ} (hm : 0 ≤ m) (em : m ≤ 1/3) (hx : 0 ≤ x) (ex : x ≤ m) :
    0 ≤ g0 m x := by
  have a := box0l (3*m)
  have d := box0r (3*m)
  rw [show 3*m/3=m by ring] at a d
  exact halves (f:=g0 m) hx ex (fun u => a u (by linarith) (by linarith))
    (fun u => d u (by linarith) (by linarith))

theorem g1_bound {m x : ℝ} (hm : 1/3 ≤ m) (em : m ≤ 1/2)
    (hx : 0 ≤ x) (ex : x ≤ 1-2*m) : 0 ≤ g1 m x := by
  have a := box1l (6*m-2)
  have d := box1r (6*m-2)
  rw [show (6*m-2+2)/6=m by ring] at a d
  exact halves (f:=g1 m) hx ex (fun u => a u (by linarith) (by linarith))
    (fun u => d u (by linarith) (by linarith))

theorem g2_bound {m x u : ℝ} (hm : 1/3 ≤ m) (em : m ≤ 1/2)
    (hx : 1-2*m ≤ x) (ex : x ≤ m) (hu : 0 ≤ u) (eu : 0 ≤ 1-u) :
    0 ≤ g2 m x u := by
  obtain ⟨a,ha,ea,e⟩ := seg hx ex
  have d := box2 (6*m-2) a u (by linarith) (by linarith) ha ea hu eu
  rwa [show (6*m-2+2)/6=m by ring,show 1-2*m+(3*m-1)*a=x by linarith] at d

theorem g3_bound {m x u : ℝ} (hm : 1/2 ≤ m) (em : m ≤ 1)
    (hx : 0 ≤ x) (ex : x ≤ 1-m) (hu : 0 ≤ u) (eu : 0 ≤ 1-u) :
    0 ≤ g3 m x u := by
  obtain ⟨a,ha,ea,e⟩ := seg hx ex
  have d := box3 (2*m-1) a u (by linarith) (by linarith) ha ea hu eu
  rwa [show (2*m-1+1)/2=m by ring,show (1-m)*a=x by linarith] at d

def tail (m t : ℝ) := ((1-m)^2+m^2-t)/2

structure Limits (m t z : ℝ) : Prop where
  pos : 0 ≤ m
  le : m ≤ 1
  tm : t ≤ m
  zm : z ≤ m*t
  tt : 0 ≤ tail m t
  zt : z ≤ m^3+(1-m)*(t-m^2)
  mid : 1/3 ≤ m → low m ≤ tail m t

def Bound (m t z x v A Q : ℝ) : Prop :=
  ∃ T Z u : ℝ, t ≤ T ∧ z ≤ Z ∧ Z ≤ 1 ∧ 0 ≤ u ∧ u ≤ v ∧ 0 ≤ gap m x u T Z A Q

theorem clamp {l a y v : ℝ} (hh : a ≤ l) (hay : a ≤ y) (hv : 0 ≤ v)
    (hy : y-l ≤ v) :
    ∃ u : ℝ, 0 ≤ u ∧ 0 ≤ 1-u ∧ a+u*(y-a) ≤ l ∧
      0 ≤ y-(a+u*(y-a)) ∧ y-(a+u*(y-a)) ≤ v := by
  obtain ⟨u,h,k,e⟩ := seg (le_min hh hay) (min_le_right l y)
  rw [mul_comm _ u] at e
  refine ⟨u,h,k,?_,?_,?_⟩
  · rw [← e]; exact min_le_left _ _
  · rw [← e]; exact sub_nonneg.mpr (min_le_right _ _)
  · rw [← e,min_def]; split <;> linarith

theorem cap_mid {m t z : ℝ} (d : Limits m t z) (hm : 1/3 ≤ m) (em : m ≤ 1/2)
    {l : ℝ} (hl : low m ≤ l) (el : l ≤ tail m t) :
    t ≤ m^2+((1-m)^2-2*l) ∧ z ≤ m^3+m*((1-m)^2-2*l) ∧ m^3+m*((1-m)^2-2*l) ≤ 1 := by
  unfold tail at el
  unfold low at hl
  have hh : t ≤ m^2+((1-m)^2-2*l) := by linarith
  refine ⟨hh, d.zm.trans ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hh d.pos]
  · have h : m^2+((1-m)^2-2*l) ≤ 1 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left h d.pos,d.le]

theorem cap_large {m t z : ℝ} (d : Limits m t z)
    {l : ℝ} (hl : 0 ≤ l) (el : l ≤ tail m t) :
    t ≤ m^2+((1-m)^2-2*l) ∧ z ≤ m^3+(1-m)*((1-m)^2-2*l) ∧
      m^3+(1-m)*((1-m)^2-2*l) ≤ 1 := by
  unfold tail at el
  have hh : t ≤ m^2+((1-m)^2-2*l) := by linarith
  have p := sub_nonneg.mpr d.le
  refine ⟨hh, d.zt.trans ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hh p]
  · nlinarith [mul_nonneg p hl,mul_nonneg d.pos p]

theorem ph_mono {t z T Z : ℝ} (ht : t ≤ T) (hz : z ≤ Z) (m : ℝ) :
    P (b Z) m ≤ P (b z) m ∧ h t z ≤ h T Z := by
  unfold P b c h
  unfold c
  constructor <;> linarith

theorem bounds {m t z x v B V : ℝ} (d : Limits m t z) (hx : 0 ≤ x) (ex : x ≤ m)
    (sx : x ≤ 1-m) (hv : 0 ≤ v) (lv : x*(1-m-x)-tail m t ≤ v)
    (hp : 2*m ≤ P (b z) m) (hh : 0 < h t z)
    (hb : 0 ≤ B) (hw : 0 ≤ V)
    (eb : 2*h t z*B = 2*h t z-m*P (b z) m)
    (ev : 4*h t z*V = 4*h t z-P (b z) m^2) :
    ∃ A Q : ℝ, 0 ≤ Q ∧ Price B V A Q ∧ Bound m t z x v A Q := by
  have p := d.pos
  rcases le_total m (1/3) with em|hm
  · have zle : z ≤ m*m := d.zm.trans (mul_le_mul_of_nonneg_left d.tm p)
    obtain ⟨a,e⟩ := ph_mono d.tm zle m
    refine ⟨alpha m,delta m,by unfold delta;linarith,
      price_small p em a hh e hb hw eb ev,m,m^2,0,d.tm,?_,?_,le_rfl,hv,g0_bound p em hx ex⟩
    · linarith
    · nlinarith
  rcases le_total m (1/2) with em|hm'
  · have hl := d.mid hm
    let T := 2*m^2+(1-2*m)^2
    have tl : t ≤ T := by unfold tail low at hl; unfold T; linarith
    obtain ⟨a,e⟩ := ph_mono tl (d.zm.trans (mul_le_mul_of_nonneg_left tl p)) m
    refine ⟨alpha m,403/500,by norm_num,price_middle hm em T rfl a hh e hb hw eb ev,?_⟩
    rcases le_total x (1-2*m) with s|s
    · obtain ⟨t1,z1,z2⟩ := cap_mid d hm em le_rfl hl
      exact ⟨_,_,0,t1,z1,z2,le_rfl,hv,g1_bound hm em hx s⟩
    · have h0 : low m ≤ x*(1-m-x) := by
        unfold low
        nlinarith [mul_nonneg (sub_nonneg.mpr s) (sub_nonneg.mpr ex)]
      obtain ⟨u,hu,eu,l1,l2,l3⟩ := clamp hl h0 hv lv
      have l0 := le_add_of_nonneg_right (mul_nonneg hu (sub_nonneg.mpr h0)) (a:=low m)
      obtain ⟨t1,z1,z2⟩ := cap_mid d hm em l0 l1
      exact ⟨_,_,_,t1,z1,z2,l2,l3,g2_bound hm em s ex hu eu⟩
  · obtain ⟨t0,z0,_⟩ := cap_large d le_rfl d.tt
    have hl := (ph_mono t0 z0 m).2
    have hh' : h t z ≤ m^2+(1-m)^2 := by unfold h c at hl ⊢; linarith
    refine ⟨0,403/500,by norm_num,price_large hm' hp hh hh' hb hw eb ev,?_⟩
    have h0 := mul_nonneg hx (sub_nonneg.mpr sx)
    obtain ⟨u,hu,eu,l1,l2,l3⟩ := clamp d.tt h0 hv lv
    rw [zero_add,sub_zero] at l1 l2 l3
    obtain ⟨t1,z1,z2⟩ := cap_large d (mul_nonneg hu h0) l1
    exact ⟨_,_,_,t1,z1,z2,l2,l3,g3_bound hm' d.le hx sx hu eu⟩
end Spectral
