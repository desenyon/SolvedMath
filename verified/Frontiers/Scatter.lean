import Frontiers.Pauling
/-! A second elimination, on the palette. Eliminating one circular
variable leaves a smaller complete graph with two systems of phases. -/
noncomputable section
namespace Ice
open Real Finset Torus MeasureTheory
open scoped ComplexConjugate
variable {C : Type}

/-- Pair variance on a finite set, for a single coordinate. -/
lemma scalar_var (s : Finset C) (h : s.Nonempty) (x : ℝ) (y : C → ℝ) :
    (∑ j ∈ s, (x-y j)^2) =
      s.card * (x - (∑ j ∈ s, y j) / s.card)^2 +
      (∑ j ∈ s, ∑ k ∈ s, (y j - y k)^2) / (2 * s.card) := by
  have p : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr h
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    ← sum_mul]
  field_simp;ring

def bary (s : Finset C) (f : C → ℂ) : ℂ :=
  ⟨(∑ j ∈ s, (f j).re)/s.card,(∑ j ∈ s, (f j).im)/s.card⟩

variable [LinearOrder C]

def halfSum (s : Finset C) (f : C → C → ℝ) :=
  ∑ j ∈ s, ∑ k ∈ s, if j < k then f j k else 0

lemma twice (s : Finset C) (f : C → C → ℝ) (sy : ∀ j k, f j k = f k j) (d : ∀ j, f j j = 0) :
    (∑ j ∈ s, ∑ k ∈ s, f j k) = 2 * halfSum s f := by
  rw [two_mul,halfSum]
  conv_rhs => rhs;rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl;intro j _
  rw [← sum_add_distrib];apply sum_congr rfl;intro k _
  rcases lt_trichotomy j k with h|rfl|h
  · simp [h,not_lt.mpr h.le]
  · simp [d]
  simp [h,not_lt.mpr h.le,sy j k]

lemma variance (s : Finset C) (h : s.Nonempty) (x : ℂ) (y : C → ℂ) :
    (∑ j ∈ s, ‖x-y j‖^2) =
      s.card * ‖x-bary s y‖^2 +
      halfSum s (fun j k => ‖y j-y k‖^2) / s.card := by
  have v := twice s (fun j k => ‖y j-y k‖^2) (fun j k => by dsimp only;rw [norm_sub_rev]) (by simp)
  rw [show halfSum s (fun j k => ‖y j-y k‖^2) = (∑ j ∈ s, ∑ k ∈ s, ‖y j-y k‖^2) / 2 by linarith]
  have sqc (a b : ℂ) : ‖a-b‖^2 = (a.re-b.re)^2+(a.im-b.im)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply];simp [sq]
  simp only [sqc,sum_add_distrib,bary]
  rw [scalar_var s h x.re (fun j => (y j).re),scalar_var s h x.im (fun j => (y j).im)]
  ring

abbrev Phases (C : Type) := C → C → ℂ
def angles (s : Finset C) (z : Phases C) (x : C → T) :=
  halfSum s (fun j k => ‖unitZ (x j) - z j k * unitZ (x k)‖^2)
def induced (z : Phases C) (i : C) : Phases C :=
  fun j k => conj (z i j) * z i k
def points (z : Phases C) (i : C) (x : C → T) := fun j => z i j * unitZ (x j)
def UnitaryPhase (z : Phases C) := ∀ i j, ‖z i j‖ = 1

omit [LinearOrder C] in
lemma induced_unit {z : Phases C} (hz : UnitaryPhase z) (i : C) : UnitaryPhase (induced z i) := by
  intro j k;simp [induced,norm_mul,hz i j,hz i k]

lemma scatter {z : Phases C} (hz : UnitaryPhase z) {i : C} {s : Finset C}
    (ne : s.Nonempty) (hi : ∀ j ∈ s, i < j) (x : C → T) (t : T) :
    angles (insert i s) z (shiftAt i x t) =
    s.card * ‖unitZ (x i + t) - bary s (points z i x)‖^2 +
    (angles s z x + angles s (induced z i) x / s.card) := by
  have out : i ∉ s := fun b => lt_irrefl i (hi i b)
  have p (j) (hj : j ∈ s) : shiftAt i x t j = x j := by
    simp [shiftAt,Pi.single_eq_of_ne (hi j hj).ne']
  have a : angles (insert i s) z (shiftAt i x t) =
      (∑ j ∈ s, ‖unitZ (x i+t) - points z i x j‖^2) + angles s z x := by
    unfold angles halfSum
    rw [sum_insert out,sum_insert out,if_neg (lt_irrefl _),zero_add]
    congr 1
    · apply sum_congr rfl;intro j hj
      simp only [if_pos (hi j hj),p j hj];simp [shiftAt,points]
    apply sum_congr rfl;intro j hj
    rw [sum_insert out,if_neg (not_lt.mpr (hi j hj).le),zero_add]
    apply sum_congr rfl;intro k hk;simp only [p j hj,p k hk]
  have b (j k : C) : ‖points z i x j-points z i x k‖ =
      ‖unitZ (x j)-induced z i j k * unitZ (x k)‖ := by
    have r : points z i x j - points z i x k =
        z i j * (unitZ (x j)-induced z i j k * unitZ (x k)) := by
      unfold points induced
      rw [mul_sub,← mul_assoc (z i j) (conj (z i j) * z i k),← mul_assoc,
        unit_product (hz i j),one_mul]
    rw [r,norm_mul,hz,one_mul]
  rw [a,variance s ne]
  simp only [halfSum,b,angles]
  ring
end Ice
