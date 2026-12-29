module
public import P.Constants
public import P.Ready

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Filter Real Data
open scoped Classical Topology

theorem bias_limit (q : ℕ) [Fact q.Prime] (odd : 2 < q)
    {p : ℕ → ℝ} {c : ℝ} (h : Window p c) (z : ℕ → ZMod q) :
    Tendsto (fun n => bias (fun _ : Fin n => seed (ZMod q) (h.1 n) (h.2.1 n)) (z n))
      atTop (𝓝 0) := by
  obtain ⟨u,up,uq,g⟩ := arc_exists q
  let a := u/10^6
  have ap : 0 < a := by unfold a;positivity
  obtain ⟨C,ha⟩ := exists_gt (max (10^6:ℝ) (exp 400/a))
  obtain ⟨f,i⟩ := max_lt_iff.mp ha
  rw [div_lt_iff₀ ap] at i
  let A : Parameters := ⟨u,a,C,10^16,1,up,uq,ap,by unfold a;linarith,le_rfl,
    f.le,by linarith,le_rfl⟩
  rw [Metric.tendsto_nhds]
  intro ε ep
  obtain ⟨d,e,b,t⟩ := Design.choose A c ep
  obtain ⟨P,Q,x,y,v⟩ := Design.select b t
  have ga : Arc (ZMod q) d.A.c := by rw [e];exact g
  have gp : Arc (ZMod q) P.c := by rw [x];exact ga
  have gq : Arc (ZMod q) Q.c := by rw [y];exact ga
  filter_upwards [b.startup v h,b.boundary v h,b.before h,b.bill_small h]
    with n r w l j
  rw [Real.dist_eq,sub_zero]
  exact (r.finite w (prime_odd q odd) ga gp gq rfl l (z n) (h.1 n) (h.2.1 n)).trans_lt j

theorem critical (q : ℕ) [Fact q.Prime] (odd : 2 < q)
    {p : ℕ → ℝ} {c : ℝ} (h : Window p c) (z : ℕ → ZMod q) :
    Tendsto (fun n => law (ZMod q) n (p n) (z n) - mixLaw (z n) (noHole c))
      atTop (𝓝 0) :=
  from_bias h z (bias_limit q odd h z)
