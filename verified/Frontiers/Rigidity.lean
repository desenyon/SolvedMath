import Frontiers.Block
/-! Strictness in the read-five inequality. A nonzero two-by-two minor of
two factors on a single coordinate makes the first averaging step strict. -/
noncomputable section
namespace Four
open Finset Stars
variable {J X V : Type} [Fintype J] [Fintype V] [Fintype X] [Nonempty X]
  [DecidableEq V] [DecidableEq J]

lemma av_lt {f g : X → ℝ} (h : ∀ x, f x ≤ g x) (x : X) (hx : f x < g x) : av f < av g :=
  div_lt_div_of_pos_right (sum_lt_sum (fun i _ => h i) ⟨x,mem_univ _,hx⟩) (by positivity)

lemma localStrict (s : Finset J) (hs : s.card = 5) (g : J → X → ℝ)
    (hg : ∀ j x, 0 < g j x) (hc : ∀ j, j ∉ s → ∀ x y, g j x = g j y)
    (j k : J) (hj : j ∈ s) (hk : k ∈ s) (a b : X)
    (minor : g j a * g k b ≠ g j b * g k a) :
    (av fun x => ∏ j, g j x) < ∏ j, rt (av fun x => g j x ^ 5) := by
  let v (j : J) := rt (av fun x => g j x ^ 5)
  have hp (j) := av_pos (fun x => pow_pos (hg j x) 5)
  have hv (j) : 0 < v j := Real.rpow_pos_of_pos (hp j) _
  let u (j : J) (x : X) := g j x / v j
  have hu (l x) : 0 < u l x := div_pos (hg _ _) (hv _)
  have eq (l) : av (fun x => (1/5:ℝ) * u l x ^ 5) = 1/5 := by
    rw [av_mul]
    simp only [u,div_pow]
    simp only [div_eq_mul_inv,av_rmul]
    rw [show v l ^ 5 = _ from fifth (hp l).le, mul_inv_cancel₀ (hp l).ne',mul_one]
  have e (x) : (∏ l ∈ s, u l x) = ∏ l, u l x := by
    apply prod_subset (subset_univ s)
    intro l _ h
    have t : v l = g l x := by
      unfold v; rw [Stars.cong (g:=fun _ : X => g l x ^5) (fun y => by rw [hc l h y x]),av_const]
      exact rev (hg l x).le
    unfold u; rw [t,div_self (hg l x).ne']
  have per (x) : (∏ l, u l x) ≤ ∑ l ∈ s, (1/5:ℝ)*u l x ^ 5 := by
    rw [← e]
    simpa [hs] using amgm s hs.le (fun l => u l x) (fun l => hu l x)
  have diff : ∃ x, u j x ^ 5 ≠ u k x ^ 5 := by
    by_contra! h
    have same (x) : u j x = u k x := by rw [← rev (hu j x).le,h,rev (hu k x).le]
    have z (l x) : g l x = u l x * v l := (div_mul_cancel₀ _ (hv l).ne').symm
    apply minor;rw [z j a,z k b,z j b,z k a,same,same];ring
  obtain ⟨x,hx⟩ := diff
  have lt := (Real.geom_mean_lt_arith_mean_weighted_iff_of_pos s (fun _ => 1/5)
    (fun l => u l x ^ 5) (by intros;norm_num) (by simp [hs])
    (fun l _ => pow_nonneg (hu l x).le _)).mpr ⟨j,hj,k,hk,hx⟩
  have fix (l) : (u l x ^ 5) ^ (1/5:ℝ) = u l x := rev (hu _ _).le
  simp only [fix,e] at lt
  have h := av_lt per x lt
  rw [av_sum] at h
  simp only [eq,sum_const,nsmul_eq_mul,hs] at h
  simp only [u,prod_div_distrib] at h
  simp only [div_eq_mul_inv,av_rmul] at h
  apply (div_lt_one (prod_pos fun l _ => hv l)).mp
  rw [div_eq_mul_inv];norm_num at h;exact h

theorem readStrict (f : J → (V → X) → ℝ) (hf : ∀ j x, 0 < f j x)
    (L : V → Finset J) (hL : ∀ i, (L i).card ≤ 5)
    (loc : ∀ i j, j ∉ L i → ∀ x y, (∀ k, k ≠ i → x k = y k) → f j x = f j y)
    (i : V) (hi : (L i).card = 5) (j k : J) (hj : j ∈ L i) (hk : k ∈ L i)
    (x a b : V → X)
    (minor : f j (mix {i} x a) * f k (mix {i} x b) ≠
      f j (mix {i} x b) * f k (mix {i} x a)) :
    (av fun x => ∏ j, f j x)^5 < ∏ j, av (fun x => f j x ^ 5) := by
  let g (j : J) (x : V → X) := rt (av fun y => f j (mix {i} x y)^5)
  have hp (l w) := av_pos fun y => pow_pos (hf l (mix {i} w y)) 5
  have gp (l w) : 0 < g l w := Real.rpow_pos_of_pos (hp l w) _
  have hc (w : V → X) (l) (hl : l ∉ L i) (y z : V → X) :
      f l (mix {i} w y) = f l (mix {i} w z) :=
    loc i l hl _ _ (by intro t ht;simp [mix,ht])
  have step : (av fun z => ∏ l, f l z) < av fun z => ∏ l, g l z := by
    conv_lhs => rw [← replaceAvg {i}]
    apply av_lt _ x
    · exact localStrict _ hi (fun l y => f l (mix {i} x y)) (fun _ _ => hf _ _)
        (hc x) j k hj hk a b minor
    · intro z; exact localAvg _ hi.le (fun l y => f l (mix {i} z y))
        (fun _ _ => hf _ _) (hc z)
  have gl (r l) (hl : l ∉ L r) (p q : V → X) (h : ∀ k, k ≠ r → p k = q k) :
      g l p = g l q := by
    unfold g;apply congrArg rt;apply Stars.cong;intro y
    rw [loc r l hl _ (mix {i} q y) (by intro t ht;simp [mix,h t ht])]
  refine (pow_lt_pow_left₀ step (av_nn fun z => prod_nonneg fun l _ => (hf _ _).le)
    (by decide : (5:ℕ) ≠ 0)).trans_le ((readFive g gp L hL gl).trans_eq ?_)
  apply prod_congr rfl;intro l _
  simp only [g,fifth (hp _ _).le]
  exact replaceAvg {i} (fun z => f l z^5)
end Four
