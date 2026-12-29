module
public import E.Forecast

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv Data Real
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {m n k : ℕ} {D : Data}
  {L : Laws F n m} {A C t : ℝ}

def Bound (L : Laws F n m) (a : ℝ) :=
  (m < n → pr (entries L) Bad ≤ a) ∧
  (∀ h : m=n, ∀ z : F, |pr (entries (h ▸ L : Laws F n n)) (fun X => pm X = z) -
    1/size F| ≤ a)

theorem Bound.bad (h : Bound L A) (e : m+k=n) :
    pr (entries L) Bad ≤ A + (if k=0 then 1/size F else 0) := by
  split
  · rename_i r
    subst k
    rw [Nat.add_zero] at e
    subst m
    have x := (abs_le.mp (h.2 rfl 0)).2
    exact (pr_mono _ (B:=fun X => pm X = 0) (fun X g => g id Function.injective_id)).trans
      (by linarith)
  rw [_root_.add_zero]
  exact h.1 (by omega)

theorem Bound.mono (h : Bound L A) (e : A ≤ C) : Bound L C :=
  ⟨fun t => (h.1 t).trans e,fun t z => (h.2 t z).trans e⟩

theorem trivial_bound (L : Laws F n m) (h : 1 ≤ A) : Bound L A := by
  refine ⟨fun _ => (pr_le _ _).trans h,?_⟩
  intro t z
  subst m
  have q : 1 ≤ size F := by unfold size; exact_mod_cast Fintype.card_pos (α:=F)
  have x : 1/size F ≤ 1 := by rw [div_le_iff₀ (size_pos _)]; linarith
  have y := one_div_pos.mpr (size_pos F)
  exact abs_le.mpr ⟨by linarith [pr_nonneg (entries L) (fun X => pm X = z)],
    by linarith [pr_le (entries L) (fun X => pm X = z)]⟩

theorem avg_abs {X : Type} [Fintype X] (p : Dist X) (f : X → ℝ) :
    |avg p f| ≤ avg p (fun x => |f x|) := by
  unfold avg
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun x _ => by rw [abs_mul,abs_of_nonneg (p.pos _)]

