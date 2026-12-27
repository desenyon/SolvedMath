module
public import M.Rows

@[expose] public section
noncomputable section
namespace Bases
open Real Finset Modulus
variable {D I : Type} [Fintype D] [Fintype I] [DecidableEq I]
  {V : I → D → ℂ}

theorem load_balance (hV : ∀ i, normalized (V i)) (h : ∀ i, 0 < load V i) (i : I) :
    1 < ∑ j, overlap (V i) (V j)^2 := by
  rw [← add_sum_erase _ _ (mem_univ i),show overlap (V i) (V i) = 1 by
    rw [overlap,show dot (V i) (V i) = 1 from hV i,norm_one],one_pow]
  have ha : load V i ≤ ∑ j ∈ univ.erase i, overlap (V i) (V j)^2 :=
    sum_le_sum fun j _ => pow_le_pow_of_le_one (nn _ _) (cap (hV i) (hV j)) (by norm_num)
  linarith [h i]

theorem weight_floor {x y : ℝ} (hx : 0 < x)  (h : y ≤ x) (u : y ≤ 1) :
    y ≤ 2*weight x := by
  have e := mul_le_mul_of_nonneg_left (tilt_small hx).le hx.le
  have a : x/(1+x) ≤ weight x := by
    rw [show x/(1+x) = x - x*(x/(1+x)) by field_simp; ring,weight]
    linarith
  have b : y ≤ 2*(x/(1+x)) := by
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith
  linarith

theorem balance_load {x : I → ℝ} (hV : ∀ i, normalized (V i))
    (hx : ∀ i, 0 < x i) (hb : Balanced V x) (i : I) :
    load V i ≤ 2 * rate (x i) := by
  have e (j : I) : overlap (V i) (V j)^4 * weight (x i) ≤
      2 * (overlap (V i) (V j)^2 * weight (x j)) := by
    have h : overlap (V i) (V j)^2 * weight (x i) ≤ x j := by
      rw [rev,← hb j]
      exact single_le_sum (f:=fun k => overlap (V j) (V k)^2 * weight (x k))
        (fun k _ => mul_nonneg (sq_nonneg _) (weight_pos (hx k)).le) (mem_univ i)
    have u : overlap (V i) (V j)^2 * weight (x i) ≤ 1 :=
      (mul_le_of_le_one_left (weight_pos (hx i)).le
        (pow_le_one₀ (nn _ _) (cap (hV i) (hV j)))).trans (weight_lt (hx i)).le
    have hw := weight_floor (hx j) h u
    nlinarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg (overlap (V i) (V j)))]
  have h : (∑ j ∈ univ.erase i, overlap (V i) (V j)^2 * weight (x j)) =
      rate (x i) * weight (x i) := by
    have a : ∑ j, overlap (V i) (V j)^2 * weight (x j) = x i := hb i
    rw [← add_sum_erase _ _ (mem_univ i),show overlap (V i) (V i) = 1 by
      rw [overlap,show dot (V i) (V i) = 1 from hV i,norm_one],one_pow,one_mul] at a
    linarith [scale_weight (hx i)]
  apply le_of_mul_le_mul_right _ (weight_pos (hx i))
  rw [load,sum_mul,mul_assoc,←h,mul_sum]
  exact sum_le_sum fun j _ => e j

theorem estimate_rates [DecidableEq D] [Nonempty I] (hV : ∀ i, normalized (V i))
    (h : ∀ i, 0 < load V i) :
    ∃ r : I → ℝ, (∀ i, 0 < r i) ∧ (∀ i, load V i ≤ 2*r i) ∧
      ∑ i, lower (r i) ≤ 2*log (gram V).permanent.re := by
  obtain ⟨x,hx,hb⟩ := balance (fun i j => overlap (V i) (V j)^2) (fun _ _ => sq_nonneg _)
    (load_balance hV h)
  have hfloor := gaussian_floor D I V x hV hx hb
  refine ⟨fun i => rate (x i),fun i => rate_pos (hx i),balance_load hV hx hb,?_⟩
  simp only [lower,scale_rate (hx _)]
  exact hfloor.2

end Bases
