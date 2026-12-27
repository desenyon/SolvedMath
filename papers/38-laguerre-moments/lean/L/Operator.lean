module
public import L.Links
@[expose] public section
noncomputable section
namespace Lag
open Set Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {t : ℝ}

theorem operator_rate [FiniteDimensional ℝ E] {f : ℝ → E →L[ℝ] F} {v : E →L[ℝ] F}
    (h : ∀ y, HasDerivAt (fun x => f x y) (v y) t) : HasDerivAt f v t := by
  have hy : univ \ {t} = ({t} : Set ℝ)ᶜ := Set.ext fun _ => and_iff_right trivial
  have he : ContinuousWithinAt (Function.update (slope f t) t v) univ t := by
    apply continuousWithinAt_clm_apply.mpr
    intro y
    have eq : (fun q => Function.update (slope f t) t v q y) =
        Function.update (slope (fun z => f z y) t) t (v y) := by
      funext z
      by_cases hz : z = t
      · simp [hz]
      rw [Function.update_of_ne hz,Function.update_of_ne hz,slope_def_module,slope_def_module]
      rfl
    rw [eq,continuousWithinAt_update_same,hy]
    exact (h y).tendsto_slope
  rw [continuousWithinAt_update_same,hy] at he
  exact hasDerivAt_iff_tendsto_slope.mpr he

theorem split_rate {f : ℝ → E × F} {v : E × F} (h : HasDerivAt f v t) :
    HasDerivAt (fun x => (f x).1) v.1 t ∧ HasDerivAt (fun x => (f x).2) v.2 t :=
  ⟨(ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt t h,
    (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt t h⟩

namespace Divided
open Layers

def vel (u v g x : ℝ) (y : Trio) : Trio :=
  (-x*y.1, u*y.2.1-g*y.2.2,v*y.2.1+u*y.2.2)
def velMap (u v g x : ℝ) : Trio →L[ℝ] Trio where
  toFun := vel u v g x
  map_add' := by intro y z;ext <;> simp [vel] <;> ring
  map_smul' := by intro r y;ext <;> simp [vel] <;> ring
  cont := by unfold vel;fun_prop
def delta (u v g x : ℝ) : Data Trio :=
  fun b => if b then (0,0,velMap u v g x) else 0

theorem make_rate {u v g x : ℝ → ℝ} {U V G X : ℝ} (c h : ℝ)
    (hu : HasDerivAt u U t) (hv : HasDerivAt v V t) (hx : HasDerivAt x X t)
    (hg : HasDerivAt (fun q => g q * v q) G t) :
    HasDerivAt (fun q => make (u q) (v q) (g q) (x q) c h) (delta U V G X) t := by
  apply hasDerivAt_pi.mpr
  intro b
  cases b
  · exact hasDerivAt_const _ _
  refine HasDerivAt.prodMk (hasDerivAt_const _ _) (HasDerivAt.prodMk (hasDerivAt_const _ _) ?_)
  apply operator_rate
  intro y
  exact (hx.neg.mul_const y.1).prodMk
    ((((hu.mul_const y.2.1).const_add y.1).sub (hg.mul_const y.2.2)).prodMk
      ((hv.mul_const y.2.1).add (hu.mul_const y.2.2)))

def solveD (u v g x c h U V G X : ℝ) :=
  rate 0 (make u v g x c h) (delta U V G X)
theorem solve_rate {u v g x : ℝ → ℝ} {U V G X : ℝ} (c h : ℝ)
    (hu : HasDerivAt u U t) (hv : HasDerivAt v V t) (hx : HasDerivAt x X t)
    (hg : HasDerivAt (fun q => g q * v q) G t) :
    HasDerivAt (fun q => solve (u q) (v q) (g q) (x q) c h)
      (solveD (u t) (v t) (g t) (x t) c h U V G X) t :=
  along 0 (make_rate c h hu hv hx hg)
end Divided
end Lag
