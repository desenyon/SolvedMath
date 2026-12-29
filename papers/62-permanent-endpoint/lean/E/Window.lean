module
public import E.Long

@[expose] public section
noncomputable section
namespace Expo
open Finset Real
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {m n k : ℕ} [NeZero n]
  {x l f u c r t W K : ℝ} {w : Fin n → ℝ} {b : Dist (Fin n)}

def mom {I : Type} [Fintype I] (w : I → ℝ) (d : ℕ) := ∑ i, (1/w i)^d

theorem heavy_rows {I : Type} [Fintype I] {w : I → ℝ} {a : ℝ}
    (p : 0 < a) (lo : ∀ i, 1 ≤ w i) (S : Finset I)
    (h : 2*a^4*mom w 4 ≤ S.card) : (S.card:ℝ)/2 ≤ (S.filter (fun i => a ≤ w i)).card := by
  let L := S.filter (fun i => ¬ a ≤ w i)
  have y : (L.card:ℝ) ≤ a^4*mom w 4 := by
    have q (i) (hi : i ∈ L) : 1 ≤ a^4*(1/w i)^4 := by
      have d := (mem_filter.mp hi).2
      have z : 0 < w i := by linarith [lo i]
      rw [← mul_pow]
      exact one_le_pow₀ (by rw [← mul_div_assoc,mul_one,le_div_iff₀ z];linarith)
    rw [mom,mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ L) (fun i _ _ => by positivity))
    simpa using sum_le_sum q
  have b : ((S.filter (fun i => a ≤ w i)).card:ℝ) + L.card = S.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=S) (fun i => a ≤ w i)
  linarith only [h,y,b]

theorem late_charge (a : Layer x l w b f u) (p : Fin n → Dist F)
    (h : ∀ i, DecayLaw l (w i) (p i)) (A : Arr F n m) (ha : ¬Bad A)
    (d : m+(k+1)=n) (z : Rate l c x (k+1) W K t) (hw : W ≤ 2)
    (cap : 2*(1000/W)^4*mom w 4 ≤ k+1) : charge p A f u b (stay l c x (k+1) W) t := by
  obtain ⟨S,j,hj⟩ := pivot_sep ha d
  have sizeS : (S.card:ℝ) = (k+1:ℝ) := by simp [j]
  have pos := z.wp
  have r : 0 < 1000/W := by positivity
  have m := heavy_rows r a.lb S (cap.trans_eq sizeS.symm)
  rw [sizeS] at m
  let T := S.filter (fun i => 1000/W ≤ w i)
  have q : Separate F (feat A) T := by
    intro i hi
    obtain ⟨g,y,u⟩ := hj i (mem_filter.mp hi).1
    exact ⟨g,y,fun j hj => u j (mem_filter.mp hj).1⟩
  have high := lt_of_not_ge (fun he => not_le.mpr (z.early he) hw)
  exact many_charge a p h A ha (mul_pos z.lp r) T q
    (fun i hi => mul_le_mul_of_nonneg_left (mem_filter.mp hi).2 a.lp.le)
    (z.boost hw m) (z.expo high m)
