import ResponseCover

/-! A fractional cover of the predecessors of x by predecessor sets of
other vertices gives a strict lower bound on its level weight. Scale all
rational costs by a common denominator B to work over the integers. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop}
  {p q c : V → ℤ} {a B : ℤ} {x : V}

private theorem cover_sum (r : V → V → Prop) (w c : V → ℤ) (S : Finset V) :
    ∑ i ∈ S, w i * weight c (firstNeighbors r i) =
      ∑ j, c j * weight w (S ∩ firstNeighbors (rev r) j) := by
  have e (j) : S ∩ firstNeighbors (rev r) j = S.filter (fun i => r i j) := by
    ext i
    simp [rev]
  have f (i) : firstNeighbors r i = univ.filter (r i) := by
    ext j
    simp
  simp only [e, f, weight, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  simp only [mul_comm]

/-- A single transpose response supplies positive weights on the predecessors
of x. Every other target captures a strictly bounded fraction of this mass. -/
theorem Least.predecessor_packing (k : Least r) (l : Levels r p q a)
    {w : V → ℤ} (h : Response (rev r) x w) {y : V} (ne : x ≠ y) :
    (a + p x) * weight w (firstNeighbors (rev r) x ∩ firstNeighbors (rev r) y) <
      p x * weight w (firstNeighbors (rev r) x) := by
  let I := fun j => firstNeighbors (rev r) j
  let W := ∑ i, w i
  let g := evalRow (rev r) w x
  have eq : W*a = p x * g := by
    have d := duality r p w
    simp only [l.out,← sum_mul] at d
    unfold W g
    rw [d,sum_eq_single x]
    · intro i _ e
      rw [h.2.2 i e,mul_zero]
    simp
  have row : g = 3 * weight w (I x) + w x - W := formula _ _ _
  have b : 3 * weight w (I x ∩ I y) + w x < W := k.reverse.response_inter h ne
  apply lt_of_mul_lt_mul_left _ (show (0:ℤ) ≤ 3 by decide)
  calc
    3 * ((a + p x) * weight w (I x ∩ I y)) =
        (a + p x) * (3 * weight w (I x ∩ I y)) := by ring
    _ < (a + p x) * (W - w x) :=
      mul_lt_mul_of_pos_left (by omega) (add_pos l.pos (l.left x))
    _ = W*a + p x * (W - w x) - a * w x := by ring
    _ ≤ W*a + p x * (W - w x) := sub_le_self _ (mul_nonneg l.pos.le (h.1 x))
    _ = 3 * (p x * weight w (I x)) := by rw [eq,row]; ring

/-- Every nonzero distribution of costs away from x gives some predecessor
whose successors receive less than the fraction p(x)/(a+p(x)) of the cost. -/
theorem Least.light_predecessor (k : Least r) (l : Levels r p q a)
    (nc : ∀ j, 0 ≤ c j) (cx : c x = 0) (pos : 0 < ∑ j, c j) :
    ∃ i, r i x ∧ (a + p x) * weight c (firstNeighbors r i) < p x * ∑ j, c j := by
  obtain ⟨w,h⟩ := k.reflects.reverse.response x
  let I := fun j => firstNeighbors (rev r) j
  have somePos : ∃ j, 0 < c j := by
    by_contra! bad
    exact pos.not_ge (sum_nonpos fun j _ => bad j)
  have strict (j) (hj : 0 < c j) :
      c j * ((a+p x)*weight w (I x ∩ I j)) < c j * (p x * weight w (I x)) :=
    mul_lt_mul_of_pos_left (k.predecessor_packing l h (by rintro rfl; omega)) hj
  by_contra! bad
  have impossible : (p x * ∑ j, c j) * weight w (I x) <
      (p x * ∑ j, c j) * weight w (I x) := by
    calc
      _ = ∑ i ∈ I x, w i * (p x * ∑ j, c j) := by rw [← sum_mul,mul_comm]; rfl
      _ ≤ ∑ i ∈ I x, w i * ((a + p x) * weight c (firstNeighbors r i)) := by
        exact sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (bad i (show rev r x i from mem_firstNeighbors.mp hi)) (h.1 i)
      _ = ∑ j, c j * ((a+p x)*weight w (I x ∩ I j)) := by
        simp only [mul_left_comm (w _) (a+p x),mul_left_comm (c _) (a+p x),← mul_sum]
        rw [cover_sum]
      _ < ∑ j, c j * (p x * weight w (I x)) := by
        apply sum_lt_sum
        · intro j _
          rcases (nc j).eq_or_lt with e|e
          · simp [← e]
          exact (strict j e).le
        obtain ⟨j,hj⟩ := somePos
        exact ⟨j,mem_univ _,strict j hj⟩
      _ = _ := by rw [← sum_mul]; ring
  exact lt_irrefl _ impossible

theorem Least.fractional_cover (k : Least r) (l : Levels r p q a)
    (nc : ∀ j, 0 ≤ c j) (cx : c x = 0) (hb : 0 < B)
    (cover : ∀ i, r i x → B ≤ weight c (firstNeighbors r i)) :
    B * a < ((∑ j, c j) - B) * p x := by
  have bc : B ≤ ∑ j, c j := by
    obtain ⟨i,hi⟩ := card_pos.mp (k.reverse.good.out x)
    exact le_trans (cover i (show rev r x i from mem_firstNeighbors.mp hi))
      (weight_mono nc (subset_univ _))
  obtain ⟨i,ix,low⟩ := k.light_predecessor l nc cx (lt_of_lt_of_le hb bc)
  have b := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (cover i ix) (add_pos l.pos (l.left x)).le) low
  rw [add_mul,mul_comm a B,mul_comm (p x) B,mul_comm (p x) (∑ j, c j)] at b
  rw [sub_mul]
  omega

theorem Least.fractional_cover_price (k : Least r) (l : Levels r p q a)
    (nc : ∀ j, 0 ≤ c j) (cx : c x = 0) (hb : 0 < B)
    (cover : ∀ i, r i x → B ≤ weight c (firstNeighbors r i))
    (budget : ∑ j, c j ≤ 2 * B) : a < p x := by
  have key := k.fractional_cover l nc cx hb cover
  have hi := mul_le_mul_of_nonneg_right
    (show (∑ j, c j) - B ≤ B by omega) (l.left x).le
  exact lt_of_mul_lt_mul_left (lt_of_lt_of_le key hi) hb.le

end
end Triangle.Strict
