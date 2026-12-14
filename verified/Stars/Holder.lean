import Stars.Average
/-! Generalized Hölder, for positive functions of independent signs, each
coordinate read at most three times. We normalize one sign at a time.
The only analytic inequality needed is the three-variable AM-GM inequality. -/
noncomputable section
namespace Stars
open Finset
variable {V J : Type} [DecidableEq V] [DecidableEq J] [Fintype V] [Fintype J]

private lemma ag (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    3 * (x * (y * z)) ≤ x^3 + y^3 + z^3 := by
  linarith [mul_nonneg (show 0 ≤ x+y+z by positivity)
    (show 0 ≤ (x-y)^2+(x-z)^2+(y-z)^2 by positivity)]

omit [Fintype J] in
private lemma few (s : Finset J) (hs : s.card ≤ 3) (f : J → ℝ) (h : ∀ i, 0 < f i) :
    3 * (∏ i ∈ s, f i) ≤ 3 + ∑ i ∈ s, (f i ^ 3 - 1) := by
  rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 by omega) with e|e|e|e
  · simp [card_eq_zero.mp e]
  · obtain ⟨a, rfl⟩ := card_eq_one.mp e
    simp only [prod_singleton,sum_singleton]
    linarith [ag _ 1 1 (h a).le (by norm_num) (by norm_num)]
  · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp e
    simp [ab]
    linarith [ag _ _ 1 (h a).le (h b).le (by norm_num)]
  · obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp e
    simp [ab,ac,bc]
    linarith [ag _ _ _ (h a).le (h b).le (h c).le]

private lemma localHolder (s : Finset J) (hs : s.card ≤ 3) (x y z : J → ℝ)
    (hx : ∀ j, 0 < x j) (hy : ∀ j, 0 < y j) (hz : ∀ j, 0 < z j)
    (he : ∀ j, x j ^ 3 + y j ^ 3 = 2 * z j ^ 3)
    (ho : ∀ j, j ∉ s → x j = y j) :
    (∏ j, x j) + (∏ j, y j) ≤ 2 * ∏ j, z j := by
  let u j := x j / z j
  let v j := y j / z j
  have hu j : 0 < u j := div_pos (hx j) (hz j)
  have hv j : 0 < v j := div_pos (hy j) (hz j)
  have eq (j) : (u j ^ 3 - 1) + (v j ^ 3 - 1) = 0 := by
    have r : u j ^ 3 + v j ^ 3 = 2 := by
      simp only [u,v,div_pow,← add_div, he, mul_div_cancel_right₀ _ (pow_ne_zero 3 (hz j).ne')]
    linarith
  have oth (j) (hj : j ∉ s) : u j = 1 ∧ v j = 1 := by
    have e := eq j
    have t : u j = v j := by simp [u,v,ho _ hj]
    rw [← t] at e
    have a : u j ^ 3 = (1:ℝ)^3 := by linarith
    have r := le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) zero_le_one a.le
    have l := le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (hu j).le a.ge
    exact ⟨le_antisymm r l,t.symm.trans (le_antisymm r l)⟩
  have hu' : (∏ j ∈ s, u j) = ∏ j, u j := prod_subset (subset_univ s) (fun j _ h => (oth j h).1)
  have hv' : (∏ j ∈ s, v j) = ∏ j, v j := prod_subset (subset_univ s) (fun j _ h => (oth j h).2)
  have sumz : (∑ j ∈ s, (u j^3 - 1)) + (∑ j ∈ s, (v j^3 - 1)) = 0 := by
    rw [← sum_add_distrib]; simp [eq]
  have bound : (∏ j, u j) + (∏ j, v j) ≤ 2 := by
    rw [← hu',← hv']; linarith [few s hs u hu, few s hs v hv]
  simp only [u,v,prod_div_distrib,← add_div] at bound
  exact (div_le_iff₀ (prod_pos fun i _ => hz i)).mp bound

def flip (i : V) (x : V → Bool) := shift (fun j => decide (j = i)) x
theorem av_flip (i : V) (f : (V → Bool) → ℝ) :
    av (fun x => f (flip i x)) = av f := av_shift _ _

def mix (s : Finset V) (x y : V → Bool) (j : V) := if j ∈ s then y j else x j
def part (s : Finset V) (f : (V → Bool) → ℝ) (x : V → Bool) :=
  av fun y => f (mix s x y) ^ 3

lemma part_step (s : Finset V) (i : V) (hi : i ∉ s) (f : (V → Bool) → ℝ) (x : V → Bool) :
    part s f x + part s f (flip i x) = 2 * part (insert i s) f x := by
  let F (y : V → Bool) := f (mix (insert i s) x y)^3
  have H (y : V → Bool) :
      f (mix s x y)^3 + f (mix s (flip i x) y)^3 = F y + F (flip i y) := by
    by_cases h : y i = x i
    · unfold F; congr 3 <;> funext j <;> by_cases e : j = i <;>
        simp [mix,flip,shift,e,hi,h]
    · rw [add_comm (F y)]
      have ht : y i = !(x i) := by revert h; cases y i <;> cases x i <;> decide
      unfold F; congr 3 <;> funext j <;> by_cases e : j = i <;>
        simp [mix,flip,shift,e,hi,ht]
  unfold part
  rw [← av_add, cong H, av_add, av_flip, two_mul]

def rt (r : ℝ) := r ^ (1/3:ℝ)
theorem rt_cube {r : ℝ} (h : 0 ≤ r) : rt r ^ 3 = r := by
  unfold rt; rw [← Real.rpow_mul_natCast h]; norm_num
theorem cube_rt {r : ℝ} (h : 0 ≤ r) : rt (r^3) = r := by
  unfold rt; rw [← Real.rpow_natCast_mul h]; norm_num

theorem holder (f : J → (V → Bool) → ℝ) (hf : ∀ j x, 0 < f j x)
    (L : V → Finset J) (hL : ∀ i, (L i).card ≤ 3)
    (loc : ∀ i j, j ∉ L i → ∀ x, f j (flip i x) = f j x) :
    (av fun x => ∏ j, f j x)^3 ≤ ∏ j, av (fun x => f j x ^ 3) := by
  let g (s : Finset V) (x : V → Bool) (j : J) := rt (part s (f j) x)
  have hp (s x j) : 0 < part s (f j) x := av_pos fun _ => pow_pos (hf _ _) _
  have gp (s x j) : 0 < g s x j := Real.rpow_pos_of_pos (hp s x j) _
  let m (s : Finset V) := av fun x => ∏ j, g s x j
  have step (s : Finset V) (i : V) (hi : i ∉ s) : m s ≤ m (insert i s) := by
    have A (x) : (∏ j, g s x j) + (∏ j, g s (flip i x) j) ≤ 2 * ∏ j, g (insert i s) x j := by
      apply localHolder (L i) (hL i) _ _ _ (gp _ _) (gp _ _) (gp _ _)
      · intro j
        simp only [g, rt_cube (hp _ _ _).le]
        exact part_step s i hi _ _
      · intro j hj; unfold g part; apply congrArg rt; apply cong; intro y
        have e : mix s (flip i x) y = flip i (mix s x y) := by
          funext k; by_cases a : k = i <;> simp [mix,flip,shift,a,hi]
        rw [e,loc i j hj]
    have B := av_mono A
    rw [av_add, av_flip i (fun x => ∏ j, g s x j), av_mul] at B
    unfold m; linarith
  have mono (s : Finset V) : m ∅ ≤ m s := by
    induction s using Finset.induction_on with
    | empty => exact le_rfl
    | @insert i s hi ih => exact ih.trans (step s i hi)
  have ini : m ∅ = av fun x => ∏ j, f j x := by
    have em (x y : V → Bool) : mix ∅ x y = x := by funext j; simp [mix]
    simp [m,g,part,em,cube_rt (hf _ _).le]
  have fin : m univ ^ 3 = ∏ j, av (fun x => f j x ^ 3) := by
    have h (j) := (av_pos (fun x => pow_pos (hf j x) 3)).le
    have um (x y : V → Bool) : mix univ x y = y := by funext j; simp [mix]
    simp [m,g,part,um,← prod_pow,rt_cube (h _)]
  rw [← fin, ← ini]; exact pow_le_pow_left₀ (av_nn fun x => prod_nonneg fun j _ => (gp _ x j).le) (mono _) _
end Stars
