module
public import E.Exceptions

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Filter
open scoped Classical
variable {V R : Type} [Fintype V] [DecidableEq V] [CommRing R] [Fintype R]
  {x : V} {C D : Finset V} {r : ℕ}

def Suitable (r : ℕ) (R : Type) [CommRing R] :=
  ∀ W : AddSubgroup R, W ≠ ⊤ → Decays r W

def tolerance (R : Type) [Fintype R] (a : ℝ) := a / 2^Fintype.card R

omit [Fintype R] in
theorem final_step (hx : x ∉ C ∪ D) (d : Disjoint C D) (c : C.card = r)
    (A : Weights V R) (i : D) (X : Weights V R) (a : R) :
    pm (r+2) (expose x A (update X (insert x (insert i.val C)) (a+1))) (insert x (C ∪ D)) =
      pm (r+2) (expose x A (update X (insert x (insert i.val C)) a)) (insert x (C ∪ D)) +
        co r D A i.val := by
  have t := extends_core C D i
  have w := expose_step (⊥ : AddSubgroup R) A X hx
    (fun h => hx (t h)) (by rw [card_insert_of_notMem (away_core d i),c]) a
  rw [coef,ite_eq_left t,sdiff_insert,union_sdiff_cancel_left d,← tag_add,← sub_eq_zero,← tag_sub,
    tag_zero,AddSubgroup.mem_bot,sub_eq_zero] at w
  exact w

variable (M : Mix)
theorem conditional (ok : Suitable r R) (hx : x ∉ C ∪ D) (d : Disjoint C D) (c : C.card = r)
    (A : Weights V R) (p : Weights V (Dist R)) (hp : ∀ E, Allowed M (p E))
    {a : ℝ} (ha : 0 < a) (z : R) :
    |mass (joint p) (fun X => pm (r+2) (expose x A X) (insert x (C ∪ D))) z - 1 / size R| ≤
      a + ind (Exceptional r (M.bound (tolerance R a)) D A) := by
  let f (X) := pm (r+2) (expose x A X) (insert x (C ∪ D))
  let b := tolerance R a
  have hb : 0 < b := by unfold b tolerance; positivity
  obtain ⟨W,hW,all⟩ := periods (mass (joint p) f) hb
  by_cases h : W = ⊤
  · apply le_trans _ (le_add_of_nonneg_right (ind_nonneg _))
    apply close_mass
    intro s y
    have t := all s (by rw [h];exact AddSubgroup.mem_top s) y
    rw [show 2^Fintype.card R * b = a by unfold b tolerance;field_simp] at t
    exact t
  have e : Exceptional r (M.bound b) D A := by
    obtain ⟨G,u,v⟩ := pull M p f hb (dirs_inj hx d)
    refine ⟨W,ok W h,G,u,fun i hi => hW _ ?_⟩
    exact smooth M p f hp hb (v i hi) _ (final_step hx d c A i)
  rw [yes e]
  have t : 1 ≤ size R := by unfold size;exact_mod_cast Fintype.card_pos (α:=R)
  have l := one_div_le_one_div_of_le zero_lt_one t
  have v := one_div_pos.mpr (size_pos R)
  have g : 0 ≤ mass (joint p) f z := pr_nonneg _ _
  have u : mass (joint p) f z ≤ 1 := pr_le _ _
  change |mass (joint p) f z - _| ≤ _
  rw [div_one] at l
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem avg_abs {X : Type} [Fintype X] (p : Dist X) (g : X → ℝ) :
    |avg p g| ≤ avg p (fun x => |g x|) := by
  unfold avg
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => by
    rw [abs_mul,abs_of_nonneg (p.pos x)])

theorem uniform_limit (R : Type) [CommRing R] [Fintype R] {a : ℝ} (ha : 0 < a) :
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (m r : ℕ), N ≤ m+r → Suitable r R →
      ∀ U : Finset V, U.card = (m+2)*(r+2) → ∀ p : Weights V (Dist R),
        (∀ E, Allowed M (p E)) → ∀ z : R,
          |mass (joint p) (fun A => pm (r+2) A U) z - 1 / size R| ≤ a := by
  obtain ⟨N,h⟩ := exceptional_rare M R (M.bound (tolerance R (a/2))) (half_pos ha)
  refine ⟨N,fun V _ _ m r hn ok U hu p hp z => ?_⟩
  rw [Nat.succ_mul] at hu
  obtain ⟨x,C,D,hx,d,c,cd,rfl⟩ := split_set (k:=0) (r:=r) (s:=(m+1)*(r+2)) hu
  let u (A : Weights V R) := mass (joint p)
    (fun X => pm (r+2) (expose x A X) (insert x (C ∪ D))) z
  have w := avg_le (joint p) (fun A => conditional M ok hx d c A p hp (half_pos ha) z)
  rw [avg_add,avg_const] at w
  have t := h V m r hn D cd p hp
  have g : mass (joint p) (fun A => pm (r+2) A (insert x (C ∪ D))) z = avg (joint p) u :=
    block_sample p (fun E => x ∈ E) (fun A => ind (pm (r+2) A (insert x (C ∪ D)) = z))
  rw [g,← avg_const (joint p) (1 / size R),← avg_sub]
  refine (avg_abs _ _).trans (w.trans ?_)
  exact (add_le_add_right t _).trans_eq (add_halves a)
