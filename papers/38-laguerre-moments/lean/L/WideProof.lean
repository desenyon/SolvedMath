module
public import L.PrepSpec
@[expose] public section
noncomputable section
namespace Lag.Pack
open Wide Cert Set Real

theorem legal_region {c : Pane} {t : ℝ} {h : Hint} (ht : c.Has t) (hc : legal c h = true) :
    region t h := by
  obtain ⟨hr,hk⟩ := ht
  cases h with
  | down h w =>
    have he : (4:ℝ)*c.hi ≤ scale := by exact_mod_cast (of_decide_eq_true hc : 4*c.hi ≤ scale)
    unfold scale at hk he
    norm_num at hk he
    rw [region]
    linarith
  | up r w =>
    have he : (scale:ℝ) ≤ 4*c.lo := by exact_mod_cast (of_decide_eq_true hc : scale ≤ 4*c.lo)
    unfold scale at hr he
    norm_num at hr he
    rw [region]
    linarith

theorem zone_rule {p b u t : ℝ} {far : Bool} (hp : p ∈ Ioo (-1) 1) (hb : b ∈ Ioo 0 π)
    (ha : 3 < meridian p b) (h : Input far p b u) (hv : Zoned far u (b^2) t) :
    wideRule p b t := by
  obtain ⟨a,c,e,hint,hu,hx,ht,hh⟩ := hv
  obtain ⟨s,hs,h₁,h₂,h₃⟩ := assigned hu hx ht
  rw [pass,Bool.and_eq_true_iff] at hh
  exact summit_ok hs hp hb ha h₁ h₂ h₃ h (legal_region ht hh.1) hh.2

theorem big_proof
    (hl : Covers (Zoned false) ⟨6597069766656,70368744177664⟩ ⟨0,21703509934080⟩ ⟨0,2199023255552⟩)
    (hh : Covers (Zoned true) ⟨0,68719476736⟩ ⟨0,21703509934080⟩ ⟨0,2199023255552⟩) :
    ∀ p ∈ Ioo (-1) 1, ∀ b ∈ Ioo 0 Real.pi, 3 < meridian p b →
      ∀ t ∈ Icc (0:ℝ) 1, wideRule p b t := by
  intro p hp b hb ha t ht
  have hx : Pane.Has ⟨0,21703509934080⟩ (b^2) := by
    norm_num [Pane.Has,scale]
    constructor
    · positivity
    have h := (sq_lt_sq₀ hb.1.le pi_pos.le).mpr hb.2
    linarith [pi_limit]
  have hy : Pane.Has ⟨0,2199023255552⟩ t := by
    norm_num [Pane.Has,scale]
    constructor <;> linarith [ht.1,ht.2]
  rcases le_total (meridian p b) 32 with he|he
  · refine zone_rule hp hb ha (far:=false) (u:=meridian p b)
      (show meridian p b ≤ 32 ∧ _ from ⟨he,rfl⟩) (hl ?_ hx hy)
    norm_num [Pane.Has,scale]
    constructor <;> linarith
  refine zone_rule hp hb ha (far:=true) (u:=ratioQ p b)
    (show 32 ≤ meridian p b ∧ _ from ⟨he,rfl⟩) (hh ?_ hx hy)
  have hn : 0 < ratioQ p b := one_div_pos.mpr (by linarith)
  have hv : ratioQ p b ≤ 1/32 := one_div_le_one_div_of_le (by norm_num) he
  norm_num [Pane.Has,scale]
  constructor <;> linarith
end Lag.Pack
