module
public import P.Stage

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Real Data Function Finset Equiv
open scoped Classical

variable {n : ℕ} {w : Fin n → ℝ} {H : ℝ}

theorem light_num (H : ℝ) (w : Fin n → ℝ) :
    lightCount H w = ((univ.filter (fun i => w i < H)).card:ℝ) := by
  simp [lightCount,ind,sum_boole]

theorem light_le (p : 0 < H) (h : ∀ i, 1 ≤ w i) : lightCount H w ≤ H^4*mom w 4 := by
  rw [lightCount,mom,mul_sum]
  apply sum_le_sum
  intro i _
  have t : 0 < w i := by linarith [h i]
  by_cases g : w i < H
  · rw [yes g,← mul_pow];apply one_le_pow₀
    rw [← mul_div_assoc,mul_one,le_div_iff₀ t];linarith
  rw [no g];positivity

namespace Stage
variable {G : Stage} {s : ℝ}

structure Active (G : Stage) (w : Fin n → ℝ) : Prop extends Fits G.D w where
  thick : G.ε ≤ G.D.l*size (Fin n)
  few : mom w 4 ≤ G.W
  sq : G.D.squareFee w ≤ cutoff G.D
  mass : G.D.massFee w ≤ 1

structure Sample (G : Stage) (w : Fin n → ℝ) (T : Finset (Fin n)) : Prop where
  wide : 1 ≤ G.D.C*G.D.l*size T
  spare : ∀ i ∈ T, 10/size T ≤ G.D.l*(w i-1)
  promote : 40 < G.D.l*size (Fin n) →
    G.D.l*size T ≤ 21 ∧ ∀ i, medium (cutoff G.D) (w i) → i ∈ T

theorem Active.rare (a : Active G w) (r : G.Ok) :
    G.D.C*G.D.l*(8*lightCount (cutoff G.D) w) ≤ 1 := by
  have l := light_le r.hp a.lower
  have e := l.trans (mul_le_mul_of_nonneg_left a.few (by positivity))
  linarith only [r.rare,mul_le_mul_of_nonneg_left e (mul_pos r.r.Cp r.r.lp).le]

theorem Sample.pos {T : Finset (Fin n)} (u : Sample G w T) (r : G.Ok) :
    Nonempty T := by
  have a : 0 < size T := pos_of_mul_pos_right (zero_lt_one.trans_le u.wide)
    (mul_pos r.r.Cp r.r.lp).le
  by_contra h
  have : IsEmpty T := not_nonempty_iff.mp h
  simp [size] at a

theorem Sample.pool {T : Finset (Fin n)} (u : Sample G w T) (r : G.Ok)
    (a : Active G w) :
    Pool (fun i : T => i.val) w G.D.l (radius G.D) (cutoff G.D) := by
  refine ⟨Subtype.val_injective,r.x,r.r.lp,r.hp,a.lower,?_,?_,fun j => u.spare _ j.property⟩
  · have c := r.r.Cp
    have v := mul_le_mul_of_nonneg_left u.wide (show 0 ≤ G.D.C^5 by positivity)
    have j : 4*G.D.C^4 ≤ G.D.C^5 := by
      rw [pow_succ G.D.C 4,mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [r.r.big]) (by positivity)
    unfold radius cutoff
    linarith only [j,v]
  exact le_of_mul_le_mul_left ((a.rare r).trans u.wide) (mul_pos r.r.Cp r.r.lp)

theorem as_card (T : Finset (Fin n)) : size T = (T.card:ℝ) := by simp [size]
