module
public import M.Invariant
public import M.Replace

@[expose] public section
noncomputable section
namespace Modulus
open Real MeasureTheory Finset
variable {D K E : Type} [Fintype D] [NormedRing E]

def Moments (f : (D → ℂ) → E) :=
  Continuous f ∧ ∀ n : ℕ, Integrable (fun z => ‖f z‖^n) (cloud D)

theorem Moments.const (a : E) : Moments (D:=D) (fun _ => a) :=
  ⟨continuous_const,fun _ => integrable_const _⟩

theorem Moments.eval (d : D) : Moments (fun z : D → ℂ => z d) :=
  ⟨continuous_apply d,fun n => integrable_comp_eval (i:=d) (μ:=fun _ : D => circular) (circular_pow n)⟩

variable {f g : (D → ℂ) → E}

theorem Moments.int (h : Moments f) : Integrable f (cloud D) := by
  apply (h.2 1).mono' h.1.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun z => by simp)

theorem Moments.add (h : Moments f) (k : Moments g) : Moments (fun z => f z + g z) := by
  refine ⟨h.1.add k.1,fun n => ?_⟩
  refine Integrable.mono' (((h.2 n).add (k.2 n)).const_mul ((2:ℝ)^n)) ?_ ?_
  · exact ((h.1.add k.1).norm.pow n).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z => by
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    calc ‖f z + g z‖^n
      _ ≤ (2 * max ‖f z‖ ‖g z‖)^n := by
        apply pow_le_pow_left₀ (norm_nonneg _)
        linarith [norm_add_le (f z) (g z),le_max_left ‖f z‖ ‖g z‖,le_max_right ‖f z‖ ‖g z‖]
      _ ≤ _ := by
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rcases le_total ‖f z‖ ‖g z‖ with hh|hh
        · rw [max_eq_right hh]; exact le_add_of_nonneg_left (by positivity)
        rw [max_eq_left hh]; exact le_add_of_nonneg_right (by positivity)

theorem Moments.mul {R : Type} [NormedCommRing R] {a b : (D → ℂ) → R}
    (h : Moments a) (k : Moments b) : Moments (fun z => a z * b z) := by
  refine ⟨h.1.mul k.1,fun n => ?_⟩
  refine Integrable.mono' ((h.2 (n*2)).add (k.2 (n*2))) ?_ ?_
  · exact ((h.1.mul k.1).norm.pow n).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z => by
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),pow_mul,pow_mul]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le (a z) (b z)) n).trans
    rw [mul_pow]
    nlinarith [sq_nonneg (‖a z‖^n-‖b z‖^n)]

theorem Moments.sum (s : Finset K) (F : K → (D → ℂ) → E) (h : ∀ i ∈ s, Moments (F i)) :
    Moments (fun z => ∑ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Moments.const _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem Moments.prod {R : Type} [NormedCommRing R] (s : Finset K) (F : K → (D → ℂ) → R)
    (h : ∀ i ∈ s, Moments (F i)) : Moments (fun z => ∏ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact Moments.const _
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

theorem Moments.observe (v : D → ℂ) : Moments (Modulus.observe v) :=
  Moments.sum univ (fun d z => v d * z d) fun d _ => (Moments.const _).mul (Moments.eval d)

theorem Moments.square (h : Moments f) : Moments (fun z => ‖f z‖^2) := by
  refine ⟨h.1.norm.pow _,fun n => ?_⟩
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_:ℝ)),←pow_mul]
  exact h.2 _

theorem warp_bound {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    warp x t ≤ rise x (1/x) + t := by
  rcases le_total t (1/x) with h|h
  · rw [warp_left h]
    apply le_add_of_le_of_nonneg _ ht
    unfold rise
    gcongr
  rw [warp_right hx h]
  exact le_add_of_nonneg_of_le (rise_pos hx _).le (mul_le_of_le_one_left ht (warpSlope_le hx))

theorem Moments.warped {x : ℝ} (hx : 0 < x) (h : Moments f) :
    Moments (fun z => warp x (‖f z‖^2)) := by
  have hc := (warp_cont hx).comp h.square.1
  refine ⟨hc,fun n => ?_⟩
  refine Integrable.mono' (((Moments.const (rise x (1/x))).add h.square).2 n) ?_ ?_
  · exact (hc.norm.pow n).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (warp_pos hx _),abs_of_pos (add_pos_of_pos_of_nonneg (rise_pos hx _) (sq_nonneg _))]
    exact pow_le_pow_left₀ (warp_pos hx _).le (warp_bound hx (sq_nonneg _)) _

end Modulus
