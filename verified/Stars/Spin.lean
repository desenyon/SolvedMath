import Stars.Moments
import Stars.Graph
noncomputable section
namespace Stars.Host
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] (G : Host V E)

theorem double_eq (s : Finset E) :
    double s G.a G.b = av fun x => ∏ i, localF (G.nb s i) x := by
  apply cong; intro x
  let g (i : V) (b : Bool) := ∏ j ∈ G.nb s i, wt (x j) b
  change _ = ∏ i, av (g i)
  rw [← av_pi]; apply cong; intro y
  have h (i : V) : g i (y i) = ∏ e ∈ G.inc s i, wt (x (G.other i e)) (y i) := by
    unfold g nb
    apply prod_image
    intro e he f hf heq
    apply G.simple; rw [G.ends s i e he,G.ends s i f hf,heq]
  simp_rw [h]
  rw [G.incidence s (fun i e => wt (x (G.other i e)) (y i))]
  apply prod_congr rfl; intro e _
  simp [other, (G.loopless e).symm, mul_comm]

variable [DecidableEq E]
theorem spin (s : Finset E) (h : ∀ i, (G.inc s i).card ≤ 3) :
    Z (G.core s) G.a G.b ^ 6 ≤
      ∏ i, if (G.inc s i).card = 3 then (272:ℝ)/243 else 1 := by
  let L := G.nb (G.core s)
  have d (i) : (L i).card ≤ 3 :=
    (G.nb_le _ _).trans ((card_le_card (G.sub_inc (filter_subset _ _) i)).trans (h i))
  have hld := holder (fun i => localF (L i)) (fun i => local_pos _) L d
    (fun i j hj => local_flip _ i (fun hi => hj (G.neigh_symm _ i j hi)))
  rw [show 6 = 2*3 by rfl,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (cover _ _ _) 3).trans ?_
  rw [G.double_eq]
  refine hld.trans (prod_le_prod ?_ ?_)
  · exact fun i _ => av_nn fun x => pow_nonneg (local_pos _ x).le _
  · intro i _; split
    · exact moment _ (d i)
    · rename_i hi; simp [L,G.core_empty s i hi, localF]

omit [Fintype V] [DecidableEq E] in
lemma factor_bound (s : Finset E) (h : ∀ i, (G.inc s i).card ≤ 3) (i : V) :
    (2:ℝ)^(3*(G.inc s i).card) * G.coeff s i ^ 6 *
      (if (G.inc s i).card = 3 then (272:ℝ)/243 else 1) ≤ 102 := by
  have hi := h i
  generalize he : (G.inc s i).card = n at hi
  unfold coeff; rw [he]
  rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 by omega) with rfl|rfl|rfl|rfl <;> norm_num

theorem spin_bound (s : Finset E) (h : ∀ i, (G.inc s i).card ≤ 3) :
    (2 ^ s.card * ((∏ i, G.coeff s i) * Z (G.core s) G.a G.b)) ^ 6 ≤
      (102:ℝ)^(Fintype.card V) := by
  rw [← mul_assoc,mul_pow]
  refine (mul_le_mul_of_nonneg_left (G.spin s h) (show 0 ≤ ((2:ℝ)^s.card * ∏ i, G.coeff s i)^6 by positivity)).trans ?_
  rw [mul_pow,G.hand,← prod_pow,← prod_mul_distrib,← prod_mul_distrib]
  simpa only [prod_const,card_univ] using
    (prod_le_prod (s:=univ) (fun i _ => show 0 ≤ (2:ℝ)^(3*(G.inc s i).card) * G.coeff s i ^ 6 *
      (if (G.inc s i).card = 3 then (272:ℝ)/243 else 1) by split <;> positivity)
      (fun i _ => G.factor_bound s h i))
end Stars.Host
