module
public import L.Inputs
@[expose] public section
noncomputable section
namespace Lag.Pack
open Cert Divided

def BaseSpec (s : ℕ → ℝ) (a b e : Box) (u x t : ℝ) :=
  let q := baseJet a b e
  let L := smallJet u x t
  Rep s q.1 (rho u x) ∧ Rep s q.2.1 (alpha u x) ∧ Rep s q.2.2.1 (sine u x) ∧
  Pair s q.2.2.2.1 L ∧ Pair s q.2.2.2.2.1 (complement x t L) ∧
    Pair s q.2.2.2.2.2 (finish u x t (rho u x) L)

theorem axis_eq (u x t : ℝ) :
    (xb x * D.fix t)*uc u x = axis u x t (rho u x) := by
  apply D.ext <;> simp [xb,uc,axis,uD]

variable {s : ℕ → ℝ} (hs : Model keep s)
  {a b e : Box} {u x t : ℝ} (ha : Rep s a u) (hb : Rep s b x) (he : Rep s e t)
  (hu : |u| ≤ 9) (hx : |x| ≤ 10) (ht : |t| ≤ 1)
include hs

theorem residual_spec {A B C W J R : DB} {U X V Y G H : DR}
    (h₁ : Dual s A U) (h₂ : Dual s B X) (h₃ : Dual s C V)
    (h₄ : Dual s W Y) (h₅ : Dual s J G) (h₆ : Dual s R H)
    (h : quadBound U X V Y G H) :
    Pair s (Cx.mk (process A B C W J R 0 36).2.1 (process A B C W J R 0 36).2.2)
      (residualJet U X V Y G H) := by
  exact (process_bounds hs h₁ h₂ h₃ h₄ h₅ h₆ h 0 36 rfl).2.2

theorem build_spec {A B C W J R S : DB}
    (h₁ : Dual s A (uc u x)) (h₂ : Dual s B (xb x)) (h₃ : Dual s C (cc u x t))
    (h₄ : Dual s W (xb x * D.fix t)) (h₅ : Dual s J (jc u x)) (h₆ : Dual s R (rc u x))
    (hd : Dual s S (span x t))
    (h : quadBound (uc u x) (xb x) (cc u x t) (xb x * D.fix t) (jc u x) (rc u x)) :
    let P := process A B C W J R 0 36
    let k := times (fixed 1 16) J
    let f : CB := ⟨D.fix (num 1)+A*k*k*S,-(times (fixed 1 8) J)⟩
    let L := Cx.times (W*A) f (Cx.mk P.2.1 P.2.2)
    let H := Cx.real (D.fix (num 2)) - Cx.act S L
    let Z := Cx.times (W*A) L H
    let q := smallJet u x t
    Pair s L q ∧ Pair s H (complement x t q) ∧ Pair s Z (finish u x t (rho u x) q) := by
  intro P k f L H Z q
  have hk := kilo hs h₅
  have hf : Pair s f (factorJet u x t) :=
    ⟨(Dual.fix hs (one_rep hs)).add ((((h₁.mul hs hk).mul hs hk).mul hs hd)),
      (milli hs h₅).neg hs⟩
  have hax := h₄.mul hs h₁
  rw [axis_eq] at hax
  have hl : Pair s L q := Pair.times hs hax hf (residual_spec hs h₁ h₂ h₃ h₄ h₅ h₆ h)
  have hh : Pair s H (complement x t q) :=
    (Pair.real hs (Dual.fix hs (two_rep hs))).sub (Pair.act hs hd hl)
  exact ⟨hl,hh,Pair.times hs hax hl hh⟩

include ha hb he hu hx ht
set_option maxHeartbeats 600000 in
theorem baseline (h : screen a b e = true) : BaseSpec s a b e u x t := by
  have hm := verify_inputs hs ha hb he hu hx ht h
  unfold InputSpec at hm
  dsimp only [inputs,ub,xBox] at hm
  obtain ⟨hU,hJ,hc,hy,hS,hr,hq⟩ := hm
  have hX : Dual s ⟨b,num 2⟩ (xb x) := ⟨hb,two_rep hs⟩
  unfold BaseSpec
  dsimp only [baseJet]
  exact ⟨hr,hJ.1,hS,build_spec hs hU hX hc (hX.scaleRight hs he) hJ hy
    (hX.scaleRight hs ((one_rep hs).sub he)) hq⟩
end Lag.Pack
