module
public import S.Compose

@[expose] public section
noncomputable section
namespace Four
open Real
open scoped ComplexConjugate

theorem ang_sum (x : ℝ) : ang x + conj (ang x) = 2*(cos x:ℂ) := by
  simp only [ang,Complex.exp_mul_I,map_add,map_mul,Complex.conj_I,←Complex.ofReal_cos,
    ←Complex.ofReal_sin,Complex.conj_ofReal]
  ring

theorem cpt_add (x : ℝ) : circlePt x + conj (circlePt x) = 2*(high x:ℂ) := by
  simp only [circlePt,map_div₀,map_add,map_one,map_ofNat,high,Complex.ofReal_div,
    Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_ofNat]
  linear_combination ang_sum x / 2

theorem cpt_mul (x : ℝ) : circlePt x * conj (circlePt x) = (high x:ℂ) := by
  simp only [circlePt,map_div₀,map_add,map_one,map_ofNat,high,Complex.ofReal_div,
    Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_ofNat]
  linear_combination ang_sum x / 4 + ang_mul x / 4

def ap (z : ℂ) := (1+z)/2
def am (z : ℂ) := (1-z)/2

theorem pair_as_diag (k : ℕ) (z : ℂ) :
    pairPoly k (z^2) = diagonal k (ap z) (am z) (am z) (ap z) := by
  rw [←arc_poly,diagonal]
  congr 1
  funext x
  congr 1
  unfold low high ap am
  push_cast
  rw [←Complex.ofReal_cos]
  linear_combination (z^2-1)/4*ang_sum x - (1-z)^2/4*ang_mul x

def mix (a b p r : ℂ) (y : ℝ) := a*p+b*ang y*r
def aa (z w : ℂ) := mix (ap z) (am z) (ap w) (am w)
def bb (z w : ℂ) := mix (ap z) (am z) (am w) (ap w)
def cc (z w : ℂ) := mix (am z) (ap z) (ap w) (am w)
def dd (z w : ℂ) := mix (am z) (ap z) (am w) (ap w)
def lin (r p : ℝ) := 2*r^2-r+(1+2*r-3*r^2)*p/2
def leftC (z w : ℂ) (y : ℝ) := bb z w y * dd z w y * conj (ang y)
def rightC (z w : ℂ) (y : ℝ) := aa z w y * cc z w y * conj (ang y)

theorem det_mix (z w : ℂ) (y : ℝ) :
    (aa z w y*dd z w y - bb z w y*cc z w y)*conj (ang y) = z*w := by
  unfold aa bb cc dd mix ap am
  linear_combination z*w*ang_mul y

theorem perm_mix (z w : ℂ) (y : ℝ) :
    (aa z w y*dd z w y + bb z w y*cc z w y)*conj (ang y) =
      (z^2+w^2)/2 + (1-(z^2+w^2)+(z*w)^2)*(high y:ℂ)/2 := by
  unfold high
  push_cast
  rw [←Complex.ofReal_cos]
  rw [show (cos y:ℂ) = (ang y+conj (ang y))/2 by rw [ang_sum]; ring]
  unfold aa bb cc dd mix ap am
  linear_combination ((1+z^2)*(1+w^2)/4+(1-z^2)*(1-w^2)*ang y/8)*ang_mul y

theorem perm_real (x y : ℝ) (z w : ℂ) (hs : z+w = 2*(high x:ℂ))
    (hm : z*w = (high x:ℂ)) :
    (aa z w y*dd z w y + bb z w y*cc z w y)*conj (ang y) = (lin (high x) (high y):ℂ) := by
  rw [perm_mix,show z^2+w^2=(z+w)^2-2*(z*w) by ring,hs,hm]
  unfold lin
  push_cast
  ring

def plus (x y : ℝ) := leftC (circlePt x) (conj (circlePt x)) y
def minus (x y : ℝ) := rightC (circlePt x) (conj (circlePt x)) y
def core (x y t : ℝ) := (lin (high x) (high y):ℂ)+plus x y*ang t+minus x y*conj (ang t)

theorem relation (x y : ℝ) :
    4*plus x y*minus x y = (lin (high x) (high y):ℂ)^2-(high x:ℂ)^2 := by
  rw [←perm_real x y _ _ (cpt_add x) (cpt_mul x),←cpt_mul x,
    ←det_mix (circlePt x) (conj (circlePt x)) y]
  unfold plus minus leftC rightC
  ring

theorem vals_triple (k : ℕ) :
    (vals k:ℂ) = ave fun x => ave fun y => ave fun t => core x y t ^ k := by
  rw [vals_avg]
  congr 1
  funext x
  rw [map_pow,pair_as_diag,pair_as_diag,composition]
  congr 1
  funext y
  congr 1
  funext t
  congr 1
  unfold core
  rw [←perm_real x y _ _ (cpt_add x) (cpt_mul x)]
  unfold plus minus leftC rightC aa bb cc dd mix compVal
  rw [ang_conj,ang_conj]
  field_simp [ang_ne]
  ring
end Four
