module
public import L.Calc
@[expose] public section
namespace Lag.Pack

structure Pane where
  lo : ℕ
  hi : ℕ

def Pane.enc (a : Pane) (i : ℕ) := band i (a.lo+a.hi) (a.hi-a.lo)

noncomputable section
def Pane.Has (a : Pane) (x : ℝ) :=
  2*a.lo ≤ scale*x ∧ scale*x ≤ 2*a.hi

theorem Pane.Has.param {a : Pane} {x : ℝ} (h : a.Has x) :
    ∃ v : ℝ, |v| ≤ 1 ∧ (↑(a.lo+a.hi:ℕ):ℝ)/scale + ↑(a.hi-a.lo:ℕ)/scale*v = x := by
  obtain ⟨h₁,h₂⟩ := h
  have hs : 0 < (scale:ℝ) := Nat.cast_pos.mpr scale_pos
  have he : a.lo ≤ a.hi := Nat.cast_le.mp (show (a.lo:ℝ) ≤ a.hi by linarith)
  rw [Nat.cast_add,Nat.cast_sub he]
  rcases eq_or_lt_of_le he with he|hl
  · rw [he] at h₁ ⊢
    exact ⟨0,by norm_num,by rw [mul_zero,add_zero,div_eq_iff hs.ne'];linarith⟩
  have hp : 0 < (a.hi:ℝ)-a.lo := sub_pos.mpr (Nat.cast_lt.mpr hl)
  refine ⟨(scale*x-(a.lo+a.hi))/(a.hi-a.lo),?_,?_⟩
  · rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_le]
    constructor <;> linarith
  field_simp
  ring

theorem Pane.Has.rep {a : Pane} {x : ℝ} {s : ℕ → ℝ} (hs : Model keep s)
    {i : ℕ} (hi : i < width) (hk : keep i)
    (hv : (↑(a.lo+a.hi:ℕ):ℝ)/scale + ↑(a.hi-a.lo:ℕ)/scale*s i = x) :
    Rep s (a.enc i) x := by
  rw [←hv]
  exact (Ball.fits_plain hs _).add (Ball.fits_atom s hi hk _)

theorem assigned {a b c : Pane} {u x t : ℝ} (ha : a.Has u) (hb : b.Has x) (hc : c.Has t) :
    ∃ s, Model keep s ∧ Rep s (a.enc 1) u ∧ Rep s (b.enc 22) x ∧ Rep s (c.enc 28) t := by
  obtain ⟨v,hv,hu⟩ := ha.param
  obtain ⟨w,hw,hx⟩ := hb.param
  obtain ⟨z,hz,ht⟩ := hc.param
  have hs := grid_model hv hw hz
  refine ⟨_,hs,Pane.Has.rep hs (by decide) (by decide) ?_,
    Pane.Has.rep hs (by decide) (by decide) ?_,Pane.Has.rep hs (by decide) (by decide) ?_⟩
  · rwa [grid_left]
  · rwa [grid_mid]
  rwa [grid_right]

def Covers (P : ℝ → ℝ → ℝ → Prop) (a b c : Pane) :=
  ∀ ⦃u x t : ℝ⦄, a.Has u → b.Has x → c.Has t → P u x t

variable {P : ℝ → ℝ → ℝ → Prop} {a b c : Pane} {i m j : ℕ}

theorem bisect {x : ℝ} (h : Pane.Has ⟨i,j⟩ x) (m : ℕ) :
    Pane.Has ⟨i,m⟩ x ∨ Pane.Has ⟨m,j⟩ x :=
  (le_total (scale*x) (2*m)).imp (fun he => ⟨h.1,he⟩) (fun he => ⟨he,h.2⟩)

theorem alongU (h : Covers P ⟨i,m⟩ b c) (k : Covers P ⟨m,j⟩ b c) :
    Covers P ⟨i,j⟩ b c := by
  intro u x t hu hx ht
  exact (bisect hu m).elim (fun e => h e hx ht) (fun e => k e hx ht)

theorem alongX (h : Covers P a ⟨i,m⟩ c) (k : Covers P a ⟨m,j⟩ c) :
    Covers P a ⟨i,j⟩ c := by
  intro u x t hu hx ht
  exact (bisect hx m).elim (fun e => h hu e ht) (fun e => k hu e ht)

theorem alongT (h : Covers P a b ⟨i,m⟩) (k : Covers P a b ⟨m,j⟩) :
    Covers P a b ⟨i,j⟩ := by
  intro u x t hu hx ht
  exact (bisect ht m).elim (fun e => h hu hx e) (fun e => k hu hx e)
end
end Lag.Pack
