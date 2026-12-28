module
public import E.Transport

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {n : ℕ} [NeZero n]

def RegularSlice (T : Cube F n) (x : V F n) (δ : ℝ) :=
  Spread T δ ∧ Low (T x) ∧ ∃ i j : Fin n, Shared T x (unitV F i) (unitV F j)

def Detect (B : Form F n) (δ : ℝ) (x : V F n) :=
  Low B ∧ ∃ i, Witness B δ i ∧ B (unitV F i) x = 0

theorem RegularSlice.detect {T : Cube F n} {x : V F n} {δ : ℝ} (reg : RegularSlice T x δ)
    (s : 0<δ) (h : Cubic T) : Detect (T x) δ x := by
  obtain ⟨g,l,i,j,w⟩ := reg
  exact ⟨l,i,⟨g.light s h w (fun t => h.hol t j),j,w.1⟩,w.2.2.1⟩

theorem RegularSlice.many {T : Cube F n} {x : V F n} {δ : ℝ} (reg : RegularSlice T x δ)
    (s : 0<δ) (u : δ<1/6) (h : Cubic T) :
    kernel (T x) ≤ 4 * av (fun y => ind (NullAt (T x) y ∧ Heavy (T y) δ)) := by
  obtain ⟨g,_,i,j,w⟩ := reg
  have k : 0 ≤ kernel (T x) := av_nonneg fun _ => ind_nonneg _
  have z (r : Fin n) : kernel (T x) ≤
      kernel (T x)*ind (Quiet T x (unitV F j) (unitV F r)) +
      2 * av (fun y => ind (NullAt (T x) y ∧ T y (unitV F j) (unitV F r) ≠ 0)) := by
    by_cases a : Quiet T x (unitV F j) (unitV F r)
    · rw [yes a,mul_one]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (av_nonneg fun _ => ind_nonneg _))
    rw [no a,mul_zero,zero_add]
    exact h.force_signal a
  have b := av_le z
  rw [av_const,av_add,av_mul,av_mul,av_swap] at b
  have e (y : V F n) :
      av (fun r : Fin n => ind (NullAt (T x) y ∧ T y (unitV F j) (unitV F r) ≠ 0)) ≤
      δ * ind (NullAt (T x) y) + ind (NullAt (T x) y ∧ Heavy (T y) δ) := by
    by_cases p : NullAt (T x) y
    · simp only [ind_and,yes p,one_mul,mul_one]
      exact notHeavy s (T y)
    simp only [ind_and,no p,zero_mul,mul_zero,av_const,zero_add,le_refl]
  have a := av_le e
  rw [av_add,av_mul] at a
  have m := mul_le_mul_of_nonneg_left (g.quiet s h w (fun t => h.hol t j)).le k
  have t := mul_le_mul_of_nonneg_left u.le k
  unfold kernel at *
  linarith

omit [Fintype F] [NeZero n] in
theorem unit_ext {B : Form F n} (h : Polar B) (z : ∀ i j, B (unitV F i) (unitV F j) = 0)
    (x y : V F n) : B x y = 0 := by
  have e (v w : V F n) (g : ∀ i, B v (unitV F i) = 0) : B v w = 0 := by
    have a : ∑ i, w i • unitV F i = w := by
      ext j
      simp [unitV,sum_apply,Pi.single_apply]
    rw [← a]
    suffices l : ∀ S : Finset (Fin n), B v (∑ i ∈ S, w i • unitV F i) = 0 from l _
    intro S
    induction S using Finset.induction_on with
    | empty => rw [sum_empty,h.zero]
    | @insert r S hr ih => rw [sum_insert hr,h.plus,h.smul,g,mul_zero,ih,zero_add]
  exact e x y fun i => by rw [h.sym]; exact e _ _ (z i)

theorem regular_cost (odd : (2:F) ≠ 0) {δ : ℝ} (s : 0<δ) (u : δ<1)
    {T : Cube F n} (h : Cubic T) (x : V F n) :
    kernel (T x) * ind (¬RegularSlice T x δ) ≤
    ind (¬Spread T δ) + ind (∀ v w, T x v w = 0) +
      kernel (T x)*ind (¬Low (T x)) +
      size F ^ 6 * av (fun y => ind (NullAt (T x) y ∧ ¬Low (T y))) := by
  have k : 0 ≤ kernel (T x) := av_nonneg fun _ => ind_nonneg _
  have m : kernel (T x) ≤ 1 := av_bound fun _ => ind_le_one _
  have a := mul_nonneg (pow_nonneg (size_pos F).le 6)
    (av_nonneg fun y => ind_nonneg (NullAt (T x) y ∧ ¬Low (T y)))
  have r := ind_nonneg (¬Spread T δ)
  have b := ind_nonneg (∀ v w, T x v w = 0)
  have c := mul_nonneg k (ind_nonneg (¬Low (T x)))
  by_cases e : RegularSlice T x δ
  · rw [no (not_not.mpr e),mul_zero]
    linarith
  rw [yes e,mul_one]
  by_cases g : Spread T δ
  · by_cases l : Low (T x)
    · by_cases z : ∀ i j, T x (unitV F i) (unitV F j) = 0
      · rw [yes (unit_ext (h.pol x) z)]
        linarith
      push Not at z
      obtain ⟨i,j,z⟩ := z
      by_cases f : ∀ y, NullAt (T x) y → Low (T y)
      · rcases h.shared odd (g.rich s u) l f i j z with w|w
        · exact (e ⟨g,l,i,j,w⟩).elim
        exact (e ⟨g,l,j,i,w⟩).elim
      push Not at f
      obtain ⟨y,ky,hy⟩ := f
      exact (h.force_high ky hy).trans (le_add_of_nonneg_left (by linarith))
    rw [yes l,mul_one]
    linarith
  rw [yes g]
  linarith
