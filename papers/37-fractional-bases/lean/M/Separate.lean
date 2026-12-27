module
public import M.Select
public import M.Merge

@[expose] public section
noncomputable section
namespace Bases
open Finset Real Modulus Sum Equiv

variable {D I J : Type} [Fintype D] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem erase_congr (e : I ≃ J) (f : I → ℝ) (g : J → ℝ)
    (h : ∀ i, f i = g (e i)) (i : I) :
    ∑ j ∈ univ.erase i, f j = ∑ j ∈ univ.erase (e i), g j := by
  rw [sum_erase_eq_sub (mem_univ _),sum_erase_eq_sub (mem_univ _),h i,
    Fintype.sum_equiv e f g h]

theorem score_congr (p : ℕ) (e : I ≃ J) (V : J → D → ℂ) (b : J → Bool) :
    score p (V ∘ e) (b ∘ e) = score p V b := by
  apply Fintype.sum_equiv e
  intro i
  unfold price
  simp only [Function.comp_apply]
  congr 3
  exact erase_congr e _ (fun j => wgt p (b (e i)) (b j) (overlap (V (e i)) (V j))) (fun _ => rfl) i

theorem load_congr (e : I ≃ J) (V : J → D → ℂ) (i : I) :
    load (V ∘ e) i = load V (e i) :=
  erase_congr e _ (fun j => overlap (V (e i)) (V j)^4) (fun _ => rfl) i

theorem splitLoad (V : I → D → ℂ) (W : J → D → ℂ) (i : I) :
    load (Sum.elim V W) (inl i) = load V i + ∑ j, overlap (V i) (W j)^4 := by
  unfold load
  rw [sum_erase_eq_sub (mem_univ _),sum_erase_eq_sub (mem_univ _),Fintype.sum_sum_type]
  simp only [elim_inl,elim_inr]
  ring

theorem splitL (p : ℕ) (V : I → D → ℂ) (W : J → D → ℂ) (a : I → Bool) (b : J → Bool)
    (i : I) :
    mass p (Sum.elim V W) (Sum.elim a b) (inl i) =
      mass p V a i + ∑ j, wgt p (a i) (b j) (overlap (V i) (W j)) := by
  unfold mass
  rw [sum_erase_eq_sub (mem_univ _),sum_erase_eq_sub (mem_univ _),Fintype.sum_sum_type]
  simp only [elim_inl,elim_inr]
  ring

theorem splitR (p : ℕ) (V : I → D → ℂ) (W : J → D → ℂ) (a : I → Bool) (b : J → Bool)
    (j : J) :
    mass p (Sum.elim V W) (Sum.elim a b) (inr j) =
      mass p W b j + ∑ i, wgt p (a i) (b j) (overlap (V i) (W j)) := by
  unfold mass
  rw [sum_erase_eq_sub (mem_univ _),sum_erase_eq_sub (mem_univ _),Fintype.sum_sum_type]
  simp only [elim_inl,elim_inr]
  have eq (i : I) : wgt p (b j) (a i) (overlap (W j) (V i)) =
      wgt p (a i) (b j) (overlap (V i) (W j)) := by rw [rev,wgt_comm]
  simp only [eq]
  ring

theorem cost_diff {x y δ : ℝ} (hx : 0 < x) (hy : 1 ≤ y) (hd : 0 ≤ δ)
    (h : x ≤ y + δ) : log x ≤ log y + δ := by
  have hy' : 0 < y := by linarith
  have he := log_le_sub_one_of_pos (div_pos hx hy')
  rw [log_div hx.ne' hy'.ne'] at he
  have hf : x/y ≤ 1+δ := (div_le_iff₀ hy').mpr (by nlinarith)
  linarith

theorem boundary (p : ℕ) (V : I → D → ℂ) (W : J → D → ℂ) (a : I → Bool) (b : J → Bool)
    (i : I) :
    price p (Sum.elim V W) (Sum.elim a b) (inl i) ≤
      price p V a i + 2 * ∑ j, wgt p (a i) (b j) (overlap (V i) (W j)) := by
  have hn := mass_nn p V a i
  have hs := sum_nonneg (s:=univ) (f:=fun j => wgt p (a i) (b j) (overlap (V i) (W j)))
    (fun _ _ => wgt_nonneg _ _ _ (nn _ _))
  rw [price,price,splitL,elim_inl]
  have hm := multi_bounds (a i)
  have he := cost_diff (show 0 < 1+(mass p V a i + ∑ j, wgt p (a i) (b j) (overlap (V i) (W j)))
    by positivity) (show 1 ≤ 1+mass p V a i by linarith) hs (by linarith)
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ multi (a i) by linarith),
    mul_le_mul_of_nonneg_right hm.2 hs]

theorem combine_price (p : ℕ) (V : I → D → ℂ) (W : J → D → ℂ) (a : I → Bool) (b : J → Bool) :
    score p (Sum.elim V W) (Sum.elim a b) ≤ score p V a + score p W b +
      4 * ∑ i, ∑ j, wgt p (a i) (b j) (overlap (V i) (W j)) := by
  have l := sum_le_sum (s:=univ) fun i _ => boundary p V W a b i
  have r := sum_le_sum (s:=univ) fun j _ => boundary p W V b a j
  have e (j : J) :
      price p (Sum.elim W V) (Sum.elim b a) (inl j) =
      price p (Sum.elim V W) (Sum.elim a b) (inr j) := by
    rw [price,price,splitL,splitR,elim_inl,elim_inr]
    have eq (i : I) : wgt p (b j) (a i) (overlap (W j) (V i)) =
        wgt p (a i) (b j) (overlap (V i) (W j)) := by rw [rev,wgt_comm]
    simp only [eq]
  have eh (j : J) (i : I) : wgt p (b j) (a i) (overlap (W j) (V i)) =
      wgt p (a i) (b j) (overlap (V i) (W j)) := by rw [rev,wgt_comm]
  simp only [e,eh,sum_add_distrib,←mul_sum] at l r
  rw [sum_comm (f:=fun j i => wgt p (a i) (b j) (overlap (V i) (W j)))] at r
  unfold score
  rw [Fintype.sum_sum_type]
  linarith only [l,r]

end Bases
