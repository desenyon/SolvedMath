import Stars.Average
/-! Read-five Hölder inequality on finite product spaces. -/
noncomputable section
namespace Four
open Finset Stars
variable {J X V : Type} [Fintype J] [Fintype V] [Fintype X] [Nonempty X]
  [DecidableEq V] [DecidableEq J]

def rt (x : ℝ) := x ^ (1/5 : ℝ)
lemma fifth {x : ℝ} (h : 0 ≤ x) : rt x ^ 5 = x := by
  unfold rt; rw [← Real.rpow_mul_natCast h];norm_num
lemma rev {x : ℝ} (h : 0 ≤ x) : rt (x^5) = x := by
  unfold rt; rw [← Real.rpow_natCast_mul h];norm_num

omit [Fintype J] in
lemma amgm (s : Finset J) (hs : s.card ≤ 5) (u : J → ℝ) (hu : ∀ j, 0 < u j) :
    (∏ j ∈ s, u j) ≤ (1-s.card/5:ℝ) + ∑ j ∈ s, (1/5:ℝ) * u j^5 := by
  let r := insert (none : Option J) (s.image some)
  let w : Option J → ℝ := fun j => match j with | none => 1-s.card/5 | some _ => 1/5
  let f : Option J → ℝ := fun j => match j with | none => 1 | some j => u j^5
  have hn : (none : Option J) ∉ s.image some := by simp
  have inj := (show Function.Injective (@Option.some J) from fun _ _ e => Option.some.inj e).injOn (s:=↑s)
  have h := Real.geom_mean_le_arith_mean_weighted r w f
    (by
      rintro (_|j) _
      · change (0:ℝ) ≤ 1-s.card/5
        have : (s.card:ℝ) ≤ 5 := by exact_mod_cast hs
        linarith
      · norm_num [w])
    (by unfold r;rw [sum_insert hn,sum_image inj];simp [w];ring)
    (by rintro (_|j) _; · norm_num [f]
        exact pow_nonneg (hu j).le _)
  unfold r at h
  rw [sum_insert hn,sum_image inj,prod_insert hn,prod_image inj] at h
  have e (j) : (u j ^ 5 : ℝ)^(1/5:ℝ) = u j := rev (hu j).le
  simp only [one_div] at e
  simpa [w,f,e] using h

lemma localAvg (s : Finset J) (hs : s.card ≤ 5) (g : J → X → ℝ)
    (hg : ∀ j x, 0 < g j x) (hc : ∀ j, j ∉ s → ∀ x y, g j x = g j y) :
    (av fun x => ∏ j, g j x) ≤ ∏ j, rt (av fun x => g j x ^ 5) := by
  let v (j : J) := rt (av fun x => g j x ^ 5)
  have hp (j) := av_pos (fun x => pow_pos (hg j x) 5)
  have hv (j) : 0 < v j := Real.rpow_pos_of_pos (hp j) _
  let u (j : J) (x : X) := g j x / v j
  have eq (j) : av (fun x => (1/5:ℝ) * u j x ^ 5) = 1/5 := by
    rw [av_mul]
    simp only [u,div_pow]
    simp only [div_eq_mul_inv,av_rmul]
    rw [show v j ^ 5 = _ from fifth (hp j).le, mul_inv_cancel₀ (hp j).ne',mul_one]
  have per (x) : (∏ j, u j x) ≤ (1-s.card/5:ℝ) + ∑ j ∈ s, (1/5:ℝ)*u j x ^ 5 := by
    have e : (∏ j ∈ s, u j x) = ∏ j, u j x := by
      apply prod_subset (subset_univ s)
      intro j _ h
      have t : v j = g j x := by
        unfold v; rw [Stars.cong (g:=fun _ : X => g j x ^5) (fun y => by rw [hc j h y x]),av_const]
        exact rev (hg j x).le
      unfold u; rw [t,div_self (hg j x).ne']
    rw [← e]
    exact amgm s hs _ (fun j => div_pos (hg _ _) (hv _))
  have h := av_mono per
  rw [av_add,av_const,av_sum] at h
  simp only [eq,sum_const,nsmul_eq_mul] at h
  simp only [u,prod_div_distrib] at h
  simp only [div_eq_mul_inv,av_rmul] at h
  apply (div_le_one (prod_pos fun j _ => hv j)).mp
  rw [div_eq_mul_inv];linarith

def mix (s : Finset V) (x y : V → X) (i : V) := if i ∈ s then y i else x i

lemma replaceAvg (s : Finset V) (f : (V → X) → ℝ) :
    av (fun x => av (fun y => f (mix s x y))) = av f := by
  let p (z : (V → X) × (V → X)) := (mix s z.1 z.2, mix s z.2 z.1)
  have inv : Function.Involutive p := by
    intro z;ext i <;> by_cases h : i ∈ s <;> simp [p,mix,h]
  have e := Equiv.sum_comp inv.toPerm (fun z => f z.1)
  change (∑ z : (V → X) × (V → X), f (mix s z.1 z.2)) = _ at e
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at e
  calc
    _ = av (fun x => av (fun _ : V → X => f x)) := by simp only [av,← sum_div,e]
    _ = _ := by simp

theorem readFive (f : J → (V → X) → ℝ) (hf : ∀ j x, 0 < f j x)
    (L : V → Finset J) (hL : ∀ i, (L i).card ≤ 5)
    (loc : ∀ i j, j ∉ L i → ∀ x y, (∀ k, k ≠ i → x k = y k) → f j x = f j y) :
    (av fun x => ∏ j, f j x)^5 ≤ ∏ j, av (fun x => f j x ^ 5) := by
  let g (s : Finset V) (j : J) (x : V → X) := rt (av fun y => f j (mix s x y)^5)
  have hp (s j x) := av_pos fun y => pow_pos (hf j (mix s x y)) 5
  have gp (s j x) : 0 < g s j x := Real.rpow_pos_of_pos (hp s j x) _
  let m (s : Finset V) := av fun x => ∏ j, g s j x
  have step (s : Finset V) (i : V) (hi : i ∉ s) : m s ≤ m (insert i s) := by
    unfold m
    conv_lhs => rw [← replaceAvg {i}]
    apply av_mono;intro x
    refine (localAvg (L i) (hL i) (fun j y => g s j (mix {i} x y)) (fun _ _ => gp _ _ _) ?_).trans_eq ?_
    · intro j hj y z;unfold g;apply congrArg rt;apply Stars.cong;intro a
      rw [loc i j hj _ (mix s (mix {i} x z) a) (by intro k hk;simp [mix,hk])]
    · apply prod_congr rfl;intro j _
      unfold g;apply congrArg rt
      simp only [fifth (hp _ _ _).le]
      conv_rhs => rw [← replaceAvg s]
      apply Stars.cong;intro y;apply Stars.cong;intro z
      have e : mix s (mix {i} x y) z = mix (insert i s) x (mix s y z) := by
        funext k;by_cases a : k = i <;> by_cases b : k ∈ s <;> simp_all only [mix,mem_singleton,mem_insert,ite_true,ite_false,or_true,or_false]
      rw [e]
  have mono (s : Finset V) : m ∅ ≤ m s := by
    induction s using Finset.induction_on with
    | empty => exact le_rfl
    | @insert i s hi ih => exact ih.trans (step s i hi)
  have ini : m ∅ = av fun x => ∏ j, f j x := by
    have em (x y : V → X) : mix ∅ x y = x := by funext j;simp [mix]
    simp [m,g,em,rev (hf _ _).le]
  have fin : m univ ^ 5 = ∏ j, av (fun x => f j x ^ 5) := by
    have h (j) := (av_pos (fun x => pow_pos (hf j x) 5)).le
    have um (x y : V → X) : mix univ x y = y := by funext j;simp [mix]
    simp [m,g,um,← prod_pow,fifth (h _)]
  rw [← fin,← ini]
  exact pow_le_pow_left₀ (av_nn fun x => prod_nonneg fun j _ => (gp _ j x).le) (mono _) _
end Four
