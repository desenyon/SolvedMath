module
public import E.Limit

@[expose] public section
noncomputable section
namespace Expo.Data
open Filter Real
open scoped Classical Topology

theorem choose_params {c δ : ℝ} (p : 0 < c) (q : c ≤ 1/4) (u : 0 < δ) :
    ∃ P : Parameters, P.c = c ∧ error P.a P.C P.R P.g < δ := by
  let a := c / 10^6
  have v : 0 < a := by unfold a;positivity
  obtain ⟨C,hC⟩ := exists_gt (max (10^6:ℝ) (max (exp 400/a) (10*tollScale/δ)))
  obtain ⟨d,b⟩ := max_lt_iff.mp hC
  obtain ⟨e,f⟩ := max_lt_iff.mp b
  have C0 : 0 < C := by linarith
  have cost : tollScale*(2/C) < δ/5 := by
    rw [← mul_div_assoc,div_lt_iff₀ C0]
    rw [div_lt_iff₀ u] at f
    linarith
  obtain ⟨R,hR⟩ := exists_gt (max (10^16:ℝ) (10*10^16/δ))
  obtain ⟨r,t⟩ := max_lt_iff.mp hR
  have R0 : 0 < R := by linarith
  have light : 2*10^16/R < δ/5 := by
    rw [div_lt_iff₀ R0]
    rw [div_lt_iff₀ u] at t
    linarith
  let z := log (δ/5)
  obtain ⟨g,hg⟩ := exists_gt (max (1:ℝ) (max (2-z) ((101+a*(C+log R)-z)/a)))
  obtain ⟨g1,y⟩ := max_lt_iff.mp hg
  obtain ⟨g2,g3⟩ := max_lt_iff.mp y
  rw [div_lt_iff₀ v] at e g3
  refine ⟨⟨c,a,C,R,g,p,q,v,by unfold a;linarith,r.le,d.le,by linarith,g1.le⟩,rfl,?_⟩
  have wall : exp (101+a*(C+log R-g)) < δ/5 := by
    rw [← lt_log_iff_exp_lt (by positivity)]
    unfold z at g3
    linarith
  have tail : exp (2-g) < δ/5 := by
    rw [← lt_log_iff_exp_lt (by positivity)]
    unfold z at g2
    linarith
  change error a C R g < δ
  unfold error
  linarith only [cost,light,wall,tail,u]
