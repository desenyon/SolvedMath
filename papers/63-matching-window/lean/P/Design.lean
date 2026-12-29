module
public import P.Tune

@[expose] public section
noncomputable section
namespace Expo.Poisson.Design
open Filter Real Data
open scoped Classical Topology
variable {X y p : ℕ → ℝ} {c U H : ℝ}
variable {d : Design} {P Q : Parameters} {ε : ℝ} {n : ℕ}

theorem pick_rows {δ U : ℝ} (dp : 0 < δ) (u : 2 ≤ δ*U)
    (w : (100/δ)^2 ≤ δ*U) :
    ∃ S : ℕ, 100*δ*U ≤ S ∧ (S:ℝ)+1 ≤ 200*δ*U ∧ 100/√(S:ℝ) ≤ δ := by
  let S := ⌈100*δ*U⌉₊
  have a : 100*δ*U ≤ S := Nat.le_ceil _
  have b := Nat.ceil_lt_add_one (by linarith only [u] : 0 ≤ 100*δ*U)
  have t : (100/δ) ≤ √(S:ℝ) := le_sqrt_of_sq_le (by linarith)
  have p : 0 < √(S:ℝ) := (by positivity : 0 < 100/δ).trans_le t
  exact ⟨S,a,by unfold S;linarith only [b,u],(div_le_iff₀ p).mpr
    (by linarith only [(div_le_iff₀ dp).mp t])⟩

def Tame (d : Design) := amplification d.U*(exp (-(d.δ*d.b))+d.η) < d.base

theorem choose (A : Parameters) (c : ℝ) (ep : 0 < ε) :
    ∃ d : Design, d.A=A ∧ d.Ok c ε ∧ d.Tame := by
  have f : 0 < firstWall A c := exp_pos _
  let κ := (ε/4)/firstWall A c
  have kp : 0 < κ := by unfold κ;positivity
  obtain ⟨δ,dp,ds,stop⟩ := pick_delta A kp
  have k := (span_top c).const_mul_atTop dp
  obtain ⟨T,t,b,u,w,lo⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((pay_high dp c).and ((k.eventually (eventually_ge_atTop 2)).and
    ((k.eventually (eventually_ge_atTop ((100/δ)^2))).and
    ((pay_low dp c).eventually_lt_const (show 0 < ε/4 by positivity)))))).exists
  let U := spanU c T
  have up : 0 < U := exp_pos _
  obtain ⟨S,l,y,r⟩ := pick_rows dp u w
  have amp : 0 < amplification U := by unfold amplification;positivity
  let η := ε/4/amplification U
  have hp : 0 < η := by unfold η;positivity
  let B := 1/δ^2
  have single : 1 ≤ B*δ^2 := (div_mul_cancel₀ _ (sq_pos_of_pos dp).ne').symm.le
  have scale : 1 ≤ B := (one_le_div (sq_pos_of_pos dp)).mpr
    (pow_le_one₀ dp.le (by linarith))
  refine ⟨⟨A,κ,T,U,S,δ,powerAt δ T,B,η,ε/2⟩,rfl,
    ⟨kp.le,by change 0 ≤ T;linarith,rfl,dp,ds,(le_div_iff₀ dp).mpr (by linarith),
    scale,single,hp,(half_pos ep),?_,stop,l,y,b,r⟩,?_⟩
  · change κ*firstWall A c+ε/2 < ε
    rw [show κ*firstWall A c=ε/4 from div_mul_cancel₀ _ f.ne']
    linarith
  change amplification U*(exp (-(δ*powerAt δ T))+η) < ε/2
  rw [mul_add,show amplification U*η=ε/4 from mul_div_cancel₀ _ amp.ne']
  linarith only [lo]

