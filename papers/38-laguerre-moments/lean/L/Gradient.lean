module
public import L.Operator
@[expose] public section
noncomputable section
namespace Lag.Divided
open Layers Set Filter Topology

def dir (u x c h U X : ℝ) := solveD u 0 0 x c h U 0 0 X
def dcD (u x U X : ℝ) := (dir u x 1 0 U X).2.1
def dsD (u x U X : ℝ) := (dir u x 0 1 U X).2.1
def sineD (u x U X : ℝ) := (dir u x 0 1 U X).1
def alphaD (u x U X : ℝ) := (dsD u x U X-alpha u x*dcD u x U X)/dc u x
def betaD (u x U X : ℝ) := (sineD u x U X-beta u x*dcD u x U X)/dc u x

theorem ratio_rate {f g : ℝ → ℝ} {t a b : ℝ} (hf : HasDerivAt f a t)
    (hg : HasDerivAt g b t) (hn : g t ≠ 0) :
    HasDerivAt (fun q => f q/g q) ((a-f t/g t*b)/g t) t := by
  convert hf.div hg hn using 1
  field_simp

theorem dir_rate {u x : ℝ → ℝ} {t U X : ℝ}
    (hu : HasDerivAt u U t) (hx : HasDerivAt x X t) (c h : ℝ) :
    HasDerivAt (fun q => solve (u q) 0 0 (x q) c h) (dir (u t) (x t) c h U X) t := by
  apply solve_rate (g:=fun _ => 0) c h hu (hasDerivAt_const _ _) hx
  simpa using hasDerivAt_const t (0:ℝ)

theorem gradient {u x : ℝ → ℝ} {t U X : ℝ}
    (hu : HasDerivAt u U t) (hx : HasDerivAt x X t) (hd : dc (u t) (x t) ≠ 0) :
    HasDerivAt (fun q => alpha (u q) (x q)) (alphaD (u t) (x t) U X) t ∧
    HasDerivAt (fun q => beta (u q) (x q)) (betaD (u t) (x t) U X) t := by
  have hc := (split_rate (split_rate (dir_rate hu hx 1 0)).2).1
  obtain ⟨hs,h⟩ := split_rate (dir_rate hu hx 0 1)
  exact ⟨ratio_rate (split_rate h).1 hc hd,ratio_rate hs hc hd⟩

theorem delta_combo (a b U X V Y : ℝ) :
    delta (a*U+b*V) 0 0 (a*X+b*Y) =
      a • delta U 0 0 X + b • delta V 0 0 Y := by
  funext k
  cases k
  · simp [delta]
  simp only [delta,↓reduceIte,Pi.add_apply,Pi.smul_apply,Prod.smul_mk,Prod.mk_add_mk,
    smul_zero,add_zero]
  congr 1
  ext <;> simp [velMap,vel]; ring

theorem dir_combo (u x c h a b U X V Y : ℝ) :
    dir u x c h (a*U+b*V) (a*X+b*Y) = a • dir u x c h U X + b • dir u x c h V Y := by
  unfold dir solveD rate
  rw [delta_combo,map_add,map_smul,map_smul]

theorem grad_combo (u x a b U X V Y : ℝ) :
    alphaD u x (a*U+b*V) (a*X+b*Y) = a*alphaD u x U X+b*alphaD u x V Y ∧
    betaD u x (a*U+b*V) (a*X+b*Y) = a*betaD u x U X+b*betaD u x V Y := by
  simp only [alphaD,betaD,dsD,dcD,sineD,dir_combo,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul]
  constructor <;> ring

theorem grad_scale (u x a U X : ℝ) :
    alphaD u x (a*U) (a*X) = a*alphaD u x U X ∧
    betaD u x (a*U) (a*X) = a*betaD u x U X := by
  simpa using grad_combo u x a 0 U X 0 0
end Lag.Divided
