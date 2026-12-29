module
public import P.Bill

@[expose] public section
noncomputable section
namespace Expo.Poisson.Design
open Filter Real Data
open scoped Classical Topology
variable {X y p : ℕ → ℝ} {c U H : ℝ}
variable {d : Design} {P Q : Parameters} {ε : ℝ} {n : ℕ}

theorem entry (d : Design) (P : Parameters) (h : Window p c) :
    Tendsto (fun n => amplification d.U*overhead (d.front p n) (d.middle P p n) d.δ)
      atTop (𝓝 (d.entryCost P c)) := by
  have l := (((((tail h d.U).const_mul 2).const_add
    (8*provisions d.b d.B)).div_const P.C).add
    (tendsto_inv_atTop_zero.comp (cap_top d.U))).const_add (exp (-(d.δ*d.b)))
  have f := ((h.slow.mul_const d.U).add (fraction h d.U d.U)).add_const (4*10^16/P.R)
  have k := ((((close d h).inv₀ one_ne_zero).sub_const 1).pow 2).const_mul d.B
  have u := (((l.add_const d.η).add f).add k).const_mul (amplification d.U)
  simp only [inv_one,sub_self,zero_mul,zero_pow (by decide : 2 ≠ 0),mul_zero,
    _root_.add_zero,_root_.zero_add] at u
  apply u.congr'
  filter_upwards with n
  simp only [Function.comp_apply,overhead,front,middle,frame,inv_div,one_div]

theorem Ok.startup (a : d.Ok c ε) (v : d.Valid P Q c) (h : Window p c) :
    ∀ᶠ n in atTop, Startup (d.front p n) (d.middle P p n) d.δ := by
  have pc : 0 < P.C := by linarith [P.big]
  filter_upwards [a.front_ok h,a.regime P h,
    (cap_top d.U).eventually (eventually_ge_atTop (3*d.U^2)),
    (thick d h).eventually (eventually_ge_atTop P.C),a.near h,
    (entry d P h).eventually_le_const v.entry] with n r b t x y f
  exact ⟨r,b,rfl,rfl,rfl,a.dp,a.ds,rfl,le_rfl,t,x,y,
    (div_le_iff₀ pc).mpr (by linarith [v.big]),a.cushion,a.depth_le,a.height,a.root,f⟩

