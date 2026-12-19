import Interior

/-! Strict local rate bounds on the rows of positive weight after
removing the two extreme rows. The classes can be any labeling
preserved across the selected internal edges. -/
open Finset
namespace Frankl.Cube
noncomputable section
open scoped Classical
variable {V X Y : Type} [DecidableEq V] [Fintype X] [DecidableEq Y]
    {r : X → Finset V} {w : X → ℝ} {a : ℝ} {D : Finset V} {d k : ℕ}
    {f : X → Y}

def Small (s : Finset X) (f : X → Y) (d k : ℕ) : Prop :=
  ∀ u ∈ s.image f, (s.filter (fun i => f i = u)).card^d ≤ 2^k

theorem local_rate (b : Least r w) (c : Capped r w a) (sub : D ⊆ ground r)
    (st : Stable r (middle r w) D f) (kp : 0 < k) (h : Small (middle r w) f d k) :
    2 * (d:ℝ) * ((D.card:ℝ)*(size w - 2*a) + ∑ x ∈ D, rebate r w x) < (k:ℝ) * size w := by
  have l := classes_rate b.table.inj b.mass st h
  refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (inside_need b c sub)
    (by positivity : 0 ≤ 2*(d:ℝ))).trans l) ?_
  exact mul_lt_mul_of_pos_left (middle_loss b) (by exact_mod_cast kp)

theorem local_threshold (b : Least r w) (sub : D ⊆ ground r)
    (st : Stable r (middle r w) D f) (kp : 0 < k) (h : Small (middle r w) f d k) :
    ∃ y ∈ ground r, (2*(d:ℝ)*D.card - k)*size w + 2*(d:ℝ)*(∑ x ∈ D, rebate r w x) <
      4*(d:ℝ)*D.card*freq r w y := by
  obtain ⟨y,hy,m⟩ := exists_max_image _ (freq r w) b.table.has_ground
  exact ⟨y,hy,by linarith only [local_rate b m sub st kp h]⟩

def Ceiling (r : X → Finset V) (w : X → ℝ) (d : ℕ) :=
  ∀ y ∈ ground r, 2*(d:ℝ)*freq r w y ≤ ((d:ℝ)-1)*size w

theorem large_class (b : Least r w) (c : Ceiling r w d) (sub : D ⊆ ground r)
    (ne : D.Nonempty) (st : Stable r (middle r w) D f) :
    ∃ u ∈ (middle r w).image f, 4^D.card < ((middle r w).filter (fun i => f i = u)).card^d := by
  by_contra! no
  have h : Small (middle r w) f d (2*D.card) := by
    intro u hu
    rw [pow_mul]
    exact no u hu
  obtain ⟨y,hy,l⟩ := local_threshold b sub st (Nat.mul_pos (by decide) (card_pos.mpr ne)) h
  have g : 0 ≤ ∑ x ∈ D, rebate r w x := sum_nonneg fun _ _ => atRow_nonneg b.mass _
  push_cast at l
  linarith only [l,mul_nonneg (Nat.cast_nonneg (α := ℝ) d) g,
    mul_le_mul_of_nonneg_left (c y hy) (Nat.cast_nonneg (α := ℝ) D.card)]

omit [DecidableEq Y] in
theorem outside_class (b : Least r w) (c : Ceiling r w d) (sub : D ⊆ ground r)
    (ne : D.Nonempty) :
    ∃ u ∈ (middle r w).image (fun i => r i \ D),
      4^D.card < ((middle r w).filter (fun i => r i \ D = u)).card^d :=
  large_class b c sub ne (outside r (middle r w) D)
end
end Frankl.Cube
