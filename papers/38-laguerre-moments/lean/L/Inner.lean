module
public import L.Pane
public import L.Gate
public import Mathlib.Analysis.Real.Pi.Bounds
@[expose] public section
namespace Lag.Pack
open Set Cert

def legal (c : Pane) : Hint → Bool
  | .down _ _ => decide (4*c.hi ≤ scale)
  | .up _ _ => decide (scale ≤ 4*c.lo)
def checked (a b c : Pane) (p : Hint) :=
  legal c p && inspect (a.enc 1) (b.enc 22) (c.enc 28) p
def side (a b c : Pane) :=
  decide (a.hi ≤ 154618822656 ∧ 21533951262720 ≤ b.lo ∧
    (c.hi ≤ 8589934592 ∨ 2190433320960 ≤ c.lo))

noncomputable section
def Near (u x t : ℝ) := u ≤ 9/128 ∧ 979/100 ≤ x ∧ (t ≤ 1/256 ∨ 255/256 ≤ t)
def admissible (u x t : ℝ) := u ∈ Icc (0:ℝ) 9 ∧ x ∈ Ioo 0 (Real.pi^2) ∧ t ∈ Icc 0 1
def normal (u x t : ℝ) := admissible u x t → ¬ Near u x t → smallRule u x t

theorem pi_limit : Real.pi^2 < 646815/65536 := by
  nlinarith [Real.pi_pos,Real.pi_lt_d6]

theorem normal_checked (a b c : Pane) (p : Hint) (h : checked a b c p = true) :
    Covers normal a b c := by
  intro u x t ha hb hc hI _
  obtain ⟨hu,hx,ht⟩ := hI
  obtain ⟨s,hs,h₁,h₂,h₃⟩ := assigned ha hb hc
  obtain ⟨hp,hi⟩ := Bool.and_eq_true_iff.mp h
  refine inspected hs h₁ h₂ h₃ ?_ ?_ ?_ ?_ hi
  · rw [abs_of_nonneg hu.1]; exact hu.2
  · rw [abs_of_pos hx.1]
    linarith [hx.2,pi_limit]
  · rw [abs_of_nonneg ht.1];exact ht.2
  obtain ⟨hr,hk⟩ := hc
  cases p with
  | down h w =>
    have he : (4:ℝ)*c.hi ≤ scale := by exact_mod_cast (of_decide_eq_true hp : 4*c.hi ≤ scale)
    unfold scale at hk he
    norm_num at hk he
    rw [region]
    linarith
  | up r w =>
    have he : (scale:ℝ) ≤ 4*c.lo := by exact_mod_cast (of_decide_eq_true hp : scale ≤ 4*c.lo)
    unfold scale at hr he
    norm_num at hr he
    rw [region]
    linarith

theorem normal_side (a b c : Pane) (h : side a b c = true) : Covers normal a b c := by
  intro u x t ha hb hc _ hn
  apply (hn _).elim
  unfold side at h
  obtain ⟨hu,hx,ht⟩ := of_decide_eq_true h
  obtain ⟨_,ha⟩ := ha
  obtain ⟨hb,_⟩ := hb
  obtain ⟨hl,hr⟩ := hc
  norm_num [scale] at ha hb hl hr
  refine ⟨?_,?_,?_⟩
  · have h : (a.hi:ℝ) ≤ 154618822656 := by exact_mod_cast hu
    linarith
  · have h : (21533951262720:ℝ) ≤ b.lo := by exact_mod_cast hx
    linarith
  rcases ht with ht|ht
  · have h : (c.hi:ℝ) ≤ 8589934592 := by exact_mod_cast ht
    left;linarith
  have h : (2190433320960:ℝ) ≤ c.lo := by exact_mod_cast ht
  right;linarith

theorem compact (h : Covers normal ⟨0,19791209299968⟩ ⟨0,21703509934080⟩ ⟨0,2199023255552⟩)
    (k : ∀ u x t, admissible u x t → Near u x t → smallRule u x t) :
    ∀ u ∈ Icc (0:ℝ) 9, ∀ x ∈ Ioo 0 (Real.pi^2), ∀ t ∈ Icc 0 1, smallRule u x t := by
  intro u hu x hx t ht
  have hi : admissible u x t := ⟨hu,hx,ht⟩
  by_cases he : Near u x t
  · exact k _ _ _ hi he
  refine h ?_ ?_ ?_ hi he
  · norm_num [Pane.Has,scale];constructor <;> linarith [hu.1,hu.2]
  · norm_num [Pane.Has,scale];constructor <;> linarith [hx.1,hx.2,pi_limit]
  norm_num [Pane.Has,scale];constructor <;> linarith [ht.1,ht.2]
end
end Lag.Pack
