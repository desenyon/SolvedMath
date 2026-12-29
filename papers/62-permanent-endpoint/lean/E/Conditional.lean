module
public import E.Window

@[expose] public section
noncomputable section
namespace Expo
open Finset Real
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {m n k : ℕ} [NeZero n]
  {x l f u c t W K : ℝ} {w : Fin n → ℝ} {b : Dist (Fin n)}

theorem conditional (odd : (2:F) ≠ 0) (a : Layer x l w b f u) (p : Fin n → Dist F)
    (h : ∀ i, DecayLaw l (w i) (p i)) (A : Arr F n m) (g : Arc F c)
    (d : m+(k+1)=n) (z : Rate l c x (k+1) W K t) (hk : 3 ≤ k)
    (cap : 2*(1000/W)^4*mom w 4 ≤ k+1) : charge p A f u b (stay l c x (k+1) W) t := by
  by_cases ha : Bad A
  · exact bad_charge a p A ha z.range.1 z.range.2 z.tp
  by_cases late : W ≤ 2
  · exact late_charge a p h A ha d z late cap
  have hw := not_le.mp late
  by_cases big : 1 < l*(k+1:ℝ)
  · obtain ⟨S,j,hj⟩ := pivot_sep ha d
    have wS : (S.card:ℝ) = (k+1:ℝ) := by simp [j]
    have high : K < (k+1:ℝ) := by
      by_contra! ee
      linarith only [big,z.low ee,z.narrow]
    exact many_charge a p h A ha a.lp S hj
      (fun i _ => le_mul_of_one_le_right a.lp.le (a.lb i))
      (by rw [wS]; exact z.distant high hw big) (z.expo high (by linarith [z.ps]))
  have sm := not_lt.mp big
  have lo := z.regular hw sm
  by_cases small : (k+1:ℝ) ≤ 1000
  · apply regular_charge a p h A ha lo z.range.2 z.tp
    have e := short_cond odd a p h g z.cp d (z.slow small) (by omega) A
    rw [no ha,mul_zero,_root_.add_zero] at e
    rw [stay,ite_eq_left small]
    exact le_add_of_le_of_nonneg e z.tp
  by_cases low : (k+1:ℝ) ≤ K
  · exact linear_charge odd a p h A ha d lo z.range.2 z.tp (z.low low)
      (by linarith [z.narrow]) (z.linear (not_le.mp small) low)
  have high := not_le.mp low
  have xp := z.xp
  apply medium_charge a p h A ha d lo z.range.2 (by positivity : 0 < 1/x^2)
    (by linarith [z.narrow]) sm (z.medium high hw)
  apply le_trans _ (z.tail high)
  rw [exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (by linarith [z.ps]) (by positivity)
