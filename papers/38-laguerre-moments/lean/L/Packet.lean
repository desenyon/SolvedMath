module
public import L.Mixture
public import L.Addition

@[expose] public section
noncomputable section
namespace Lag
open Real Set MeasureTheory

abbrev Packet := Icc (-2:ℝ) 2 × Icc (0:ℝ) 4

def Joint (μ : Measure Packet) : Prop :=
  ∀ (d : ℝ), d^2=1 → ∀ (k : ℕ) (t : ℝ), 0 < t →
    wave d k t ^ 2 =
      ∫ p, exp (p.1.val*t) * bes (freq d k * p.2.val * t) ∂μ

def jointRate (a : ℝ) (p : Packet × ℝ) := a - p.1.1.val
def jointRadius (y : ℝ) (p : Packet × ℝ) := merge (√y) (√p.1.2.val) p.2
def angles := volume.restrict (Ioc (0:ℝ) (2*π))

instance : IsFiniteMeasure angles := by unfold angles;infer_instance

theorem rate_min (a : ℝ) (p : Packet × ℝ) : a-2 ≤ jointRate a p :=
  sub_le_sub_left p.1.1.property.2 _

theorem radius_nonneg (y : ℝ) (p : Packet × ℝ) : 0 ≤ jointRadius y p := sq_nonneg _

theorem radius_max (y : ℝ) (p : Packet × ℝ) : |jointRadius y p| ≤ (√y + √4)^2 := by
  rw [abs_of_nonneg (radius_nonneg y p)]
  refine (merge_bound _ _ _).trans ?_
  rw [abs_of_nonneg (sqrt_nonneg _),abs_of_nonneg (sqrt_nonneg _)]
  have h := p.1.2.property.2
  gcongr

theorem joint_int {μ : Measure Packet} [IsFiniteMeasure μ] (m k : ℕ)
    {d a : ℝ} (hd : d^2=1) (ha : m < a-2) (y : ℝ) :
    Integrable (Function.uncurry (fun p t => mode m d (jointRate a p) (jointRadius y p) k t))
      ((μ.prod angles).prod (volume.restrict (Ioi 0))) :=
  mode_int m k hd ha (by unfold jointRate;fun_prop)
    (by unfold jointRadius merge;fun_prop) (rate_min a) (radius_max y)

theorem joint_inner (m k : ℕ) (d a t : ℝ) {y : ℝ} (hy : 0 ≤ y) (p : Packet) :
    (∫ x, mode m d (jointRate a (p,x)) (jointRadius y (p,x)) k t ∂angles) =
    (2*π * mode m d a y k t) * (exp (p.1.val*t) * bes (freq d k * p.2.val * t)) := by
  have e := addition (√y) (√p.2.val) (freq d k*t)
  rw [sq_sqrt hy,sq_sqrt p.2.property.1,mean,intervalIntegral.integral_of_le
    (show (0:ℝ) ≤ 2*π by positivity),div_eq_iff (by positivity : (2:ℝ)*π ≠ 0)] at e
  unfold mode jointRate jointRadius angles
  dsimp
  simp_rw [mul_right_comm (freq d k) _ t]
  rw [integral_const_mul,e,show -((a-p.1.val)*t) = -(a*t)+p.1.val*t by ring,exp_add]
  ring
end Lag
