module
public import M.Drop
public import M.Remove

@[expose] public section
noncomputable section
namespace Bases
open Finset Real Modulus Sum Equiv
variable {D J : Type} [Fintype D] [Fintype J] [DecidableEq J]
  {W : J → D → ℂ} {b : J → Bool} {p : ℕ} {u v : D → ℂ}

theorem price_right (j : J) (z : D → ℂ) (E : Bool → J → ℝ) (hn : ∀ i j, 0 ≤ E i j)
    (hd : ∀ i j, wgt p false (b j) (overlap (two u v i) (W j)) ≤
      wgt p true (b j) (overlap z (W j)) / 2 + E i j) :
    price p (Sum.elim (two u v) W) (Sum.elim plain b) (inr j) ≤
    price p (Sum.elim (one z) W) (Sum.elim doubled b) (inr j) + 2*∑ i, E i j := by
  have he : mass p (Sum.elim (two u v) W) (Sum.elim plain b) (inr j) ≤
      mass p (Sum.elim (one z) W) (Sum.elim doubled b) (inr j) + ∑ i, E i j := by
    rw [splitR,splitR,Fintype.sum_bool,Fintype.sum_unique,Fintype.sum_bool]
    have hh := sum_le_sum (s:=univ) fun i _ => hd i j
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul] at hh
    norm_num at hh
    unfold plain doubled one
    linarith only [hh]
  have ha := mass_nn p (Sum.elim (two u v) W) (Sum.elim plain b) (inr j)
  have hc := mass_nn p (Sum.elim (one z) W) (Sum.elim doubled b) (inr j)
  have ht := sum_nonneg (s:=univ) fun i _ => hn i j
  have h := cost_diff (by linarith : 0 < 1+mass p (Sum.elim (two u v) W) (Sum.elim plain b) (inr j))
    (by linarith : 1 ≤ 1+mass p (Sum.elim (one z) W) (Sum.elim doubled b) (inr j)) ht (by linarith)
  rw [price,price,elim_inr,elim_inr]
  have hm := multi_bounds (b j)
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ multi (b j) by linarith),
    mul_le_mul_of_nonneg_right hm.2 ht]

theorem change_bound (hp : Good p) (h : overlap u v ≤ 1) (lo : 99/100 ≤ overlap u v)
    (z : D → ℂ) (E : Bool → J → ℝ) (hn : ∀ i j, 0 ≤ E i j)
    (hd : ∀ i j, wgt p false (b j) (overlap (two u v i) (W j)) ≤
      wgt p true (b j) (overlap z (W j)) / 2 + E i j)
    (he : ∀ i, ∑ j, E i j ≤ (1-overlap u v)/10^12) :
    score p (Sum.elim (two u v) W) (Sum.elim plain b) ≤
      2 * log (1+overlap u v ^ 2) + score p (Sum.elim (one z) W) (Sum.elim doubled b) := by
  have hr := sum_le_sum (s:=univ) fun j _ => price_right j z E hn hd
  rw [sum_add_distrib,←mul_sum,sum_comm (f:=fun j i => E i j),Fintype.sum_bool] at hr
  have hl (i : Bool) := price_left hp i h lo z E hn hd
  rw [score,score,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_bool,Fintype.sum_unique (ι:=Unit)]
  change _ ≤ _ + (2 * log (1+mass p (Sum.elim (one z) W) (Sum.elim doubled b) (inl ())) + _)
  linarith only [hr,hl false,hl true,he false,he true,h]

theorem replace_pair [Nonempty D] (hp : Good p) (hu : normalized u) (hv : normalized v)
    (hw : ∀ j, normalized (W j)) (lo : 99/100 ≤ overlap u v)
    (hs : ∀ i j, weak false (b j) (overlap (two u v i) (W j)))
    (hl : ∀ i, (∑ j, overlap (two u v i) (W j)^4) ≤ cutoff)
    (ih : ∀ z, normalized z → Solved p (Sum.elim (one z) W) (Sum.elim doubled b)) :
    Solved p (Sum.elim (two u v) W) (Sum.elim plain b) := by
  obtain ⟨z,hz⟩ := middle_exists hu hv lo
  have h := cap hu hv
  let δ := 1-overlap u v
  have hd : 0 ≤ δ := sub_nonneg.mpr h
  have hd' : δ ≤ 1 := sub_le_self _ (nn u v)
  let E := fun i j => edge*δ*overlap (two u v i) (W j)^4
  have hn (i j) : 0 ≤ E i j := by have := edge_pos;unfold E;positivity
  have he (i) : (∑ j, E i j) ≤ (1-overlap u v)/10^12 := by
    unfold E
    rw [←mul_sum]
    apply le_trans (mul_le_mul_of_nonneg_left (hl i) (mul_nonneg edge_pos.le hd))
    unfold δ
    exact le_of_eq (by linear_combination (1-overlap u v)*edge_scaled)
  have hx (i j) : wgt p false (b j) (overlap (two u v i) (W j)) ≤
      wgt p true (b j) (overlap z (W j)) / 2 + E i j := by
    apply drop_edge hp (nn _ _) hd hd' (hs i j)
    cases i
    · exact hz.left _ (hw j)
    · exact hz.right _ (hw j)
  have hy := ih z hz.unit
  obtain ⟨hpos,ht⟩ := combine_ok (by positivity) hy.1 (merge hz hu hv lo W) le_rfl hy.2
  exact ⟨hpos,(change_bound hp h lo z E hn hx he).trans ht⟩

end Bases
