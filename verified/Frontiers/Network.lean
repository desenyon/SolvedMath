import Stars.Average
/-! Local coefficient comparison inside an arbitrary finite product.
The sign set may already include both copies of the edges. -/
noncomputable section
namespace Four
open Stars Finset
variable {E V : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]

def chi (s : Finset E) (x : E → Bool) := ∏ i ∈ s, sgn (x i)
def coeff (f : (E → Bool) → ℝ) (s : Finset E) := av fun x => f x * chi s x

lemma orthogonal (x y : E → Bool) :
    (∑ s : Finset E, chi s x * chi s y) =
      if x = y then (Fintype.card (E → Bool) : ℝ) else 0 := by
  have e := prod_one_add (s:=univ) (f:=fun i => sgn (x i) * sgn (y i))
  rw [show (univ : Finset E).powerset = univ by ext;simp] at e
  simp only [chi,← prod_mul_distrib]
  rw [← e]
  split
  · rename_i h; subst y
    have t (i) : 1 + sgn (x i) * sgn (x i) = 2 := by cases h : x i <;> norm_num [sgn]
    simp [t,Fintype.card_fun]
  · rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ i)
    revert hi;cases x i <;> cases y i <;> norm_num [sgn]

theorem inverse (f : (E → Bool) → ℝ) (x : E → Bool) :
    (∑ s, coeff f s * chi s x) = f x := by
  unfold coeff
  simp_rw [← av_rmul, mul_assoc,← av_sum,← mul_sum,orthogonal]
  unfold av
  simp [mul_ite, Fintype.card_ne_zero]

def character (s : V → Finset E) (x : E → Bool) := ∏ i, chi (s i) x
omit [DecidableEq V] in
lemma positive (s : V → Finset E) : 0 ≤ av (character s) := by
  have step (x y : E → Bool) : character s (shift x y) = character s x * character s y := by
    unfold character
    rw [← prod_mul_distrib]
    apply prod_congr rfl;intro i _
    unfold chi;rw [← prod_mul_distrib]
    apply prod_congr rfl;intro j _
    simp only [shift]
    cases x j <;> cases y j <;> norm_num [sgn]
  have e (x : E → Bool) := av_shift x (character s)
  simp only [step,av_mul] at e
  have t := Stars.cong (X:=E → Bool) e
  rw [av_rmul,av_const] at t
  exact t ▸ mul_self_nonneg (av (character s))

theorem expansion (f : V → (E → Bool) → ℝ) :
    (av fun x => ∏ v, f v x) =
      ∑ s : V → Finset E, (∏ v, coeff (f v) (s v)) * av (character s) := by
  have e (x) : (∏ v, f v x) =
      ∑ s : V → Finset E, (∏ v, coeff (f v) (s v)) * character s x := by
    have t := Fintype.prod_sum (κ:=fun _ : V => Finset E)
      (fun v s => coeff (f v) s * chi s x)
    simp only [inverse,prod_mul_distrib] at t
    exact t
  simp_rw [e,av_sum,av_mul]

/-- The majorization rule of Section 2. -/
theorem compare (f g : V → (E → Bool) → ℝ)
    (h : ∀ v s, |coeff (f v) s| ≤ coeff (g v) s) :
    (av fun x => ∏ v, f v x) ≤ av fun x => ∏ v, g v x := by
  rw [expansion,expansion]
  apply sum_le_sum;intro s _
  apply mul_le_mul_of_nonneg_right _ (positive s)
  apply (le_abs_self _).trans
  rw [Finset.abs_prod]
  exact prod_le_prod (fun _ _ => abs_nonneg _) (fun v _ => h v (s v))

theorem switched (f g : V → (E → Bool) → ℝ)
    (h : ∀ s : V → Finset E, av (character s) ≠ 0 →
      |∏ v, coeff (f v) (s v)| = ∏ v, coeff (g v) (s v)) :
    (av fun x => ∏ v, f v x) ≤ av fun x => ∏ v, g v x := by
  rw [expansion,expansion]
  apply sum_le_sum;intro s _
  by_cases e : av (character s) = 0
  · simp [e]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans_eq (h s e)) (positive s)
end Four
