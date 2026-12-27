module
public import L.Runoff
@[expose] public section
noncomputable section
namespace Lag.Lift
open Layers Set Filter Topology

def blockD (b : Bool) (U X C W H : ℝ) (y : Quad) : Quad :=
  if b then
    ((U*y.1.1-X*y.1.2,0),H*y.2.1-W*y.2.2,C*y.2.2)
  else
    ((-(X*y.1.2),U*y.1.2),C*y.2.1-W*y.2.2,H*y.2.2)

def opD (b : Bool) (U X C W H : ℝ) : Quad →L[ℝ] Quad where
  toFun := blockD b U X C W H
  map_add' := by intro y z;cases b <;> ext <;> simp [blockD] <;> ring
  map_smul' := by intro r y;cases b <;> ext <;> simp [blockD] <;> ring
  cont := by unfold blockD;cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop

def seedD (U X C W J R H : ℝ) : Data Quad :=
  fun b => (((if b then (0:ℝ) else -J,0),0,0),((if b then -R else 0,0),0,0),opD b U X C W H)

variable {u x c w j r : ℝ → ℝ} {U X C W J R H t : ℝ}

theorem op_rate (b : Bool) (hu : HasDerivAt u U t) (hx : HasDerivAt x X t)
    (hc : HasDerivAt c C t) (hw : HasDerivAt w W t)
    (hh : HasDerivAt (fun q => u q*c q) H t) :
    HasDerivAt (fun q => op b (u q) (x q) (c q) (w q)) (opD b U X C W H) t := by
  apply operator_rate
  intro y
  cases b
  · have he := (hx.mul_const y.1.2).const_sub y.1.1
    exact (he.prodMk ((hu.mul_const y.1.2).const_add y.1.1)).prodMk
      ((((hc.mul_const y.2.1).sub (hw.mul_const y.2.2)).add_const y.1.2).prodMk
        ((hh.mul_const y.2.2).const_add y.2.1))
  exact (((hu.mul_const y.1.1).sub (hx.mul_const y.1.2)).prodMk
    (hasDerivAt_const _ (y.1.1+y.1.2))).prodMk
    ((((hh.mul_const y.2.1).sub (hw.mul_const y.2.2)).add_const y.1.2).prodMk
      ((hc.mul_const y.2.2).const_add y.2.1))

theorem seed_rate (hu : HasDerivAt u U t) (hx : HasDerivAt x X t)
    (hc : HasDerivAt c C t) (hw : HasDerivAt w W t) (hj : HasDerivAt j J t)
    (hr : HasDerivAt r R t) (hh : HasDerivAt (fun q => u q*c q) H t) :
    HasDerivAt (fun q => seed (u q) (x q) (c q) (w q) (j q) (r q))
      (seedD U X C W J R H) t := by
  apply hasDerivAt_pi.mpr
  intro b
  unfold seed seedD
  refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ (op_rate b hu hx hc hw hh))
  · cases b
    · exact (hj.neg.prodMk (hasDerivAt_const _ _)).prodMk (hasDerivAt_const _ _)
    exact hasDerivAt_const t (((1,0),0,0):Quad)
  cases b
  · exact hasDerivAt_const t (0:Quad)
  exact (hr.neg.prodMk (hasDerivAt_const _ _)).prodMk (hasDerivAt_const _ _)

theorem seed_scale (a U X C W J R H : ℝ) :
    seedD (a*U) (a*X) (a*C) (a*W) (a*J) (a*R) (a*H) = a • seedD U X C W J R H := by
  funext b
  cases b <;> ext <;> simp [seedD,opD,blockD]

def response (u x c w j r U X C W J R : ℝ) :=
  rate 0 (seed u x c w j r) (seedD U X C W J R (U*c+u*C))

theorem run_rate {a : ℝ} (hu : HasDerivAt u (a*U) t) (hx : HasDerivAt x (a*X) t)
    (hc : HasDerivAt c (a*C) t) (hw : HasDerivAt w (a*W) t) (hj : HasDerivAt j (a*J) t)
    (hr : HasDerivAt r (a*R) t) :
    HasDerivAt (fun q => run (u q) (x q) (c q) (w q) (j q) (r q))
      (a • response (u t) (x t) (c t) (w t) (j t) (r t) U X C W J R) t := by
  have ht := along 0 (seed_rate hu hx hc hw hj hr (hu.mul hc))
  rw [show a*U*c t + u t*(a*C) = a*(U*c t+u t*C) by ring,seed_scale,rate,map_smul] at ht
  exact ht
end Lag.Lift
