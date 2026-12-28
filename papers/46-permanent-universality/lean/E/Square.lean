module
public import E.Exceptions

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Filter Topology
open scoped Classical
variable {F : Type} [Field F] [Fintype F] (M : Mix F) {m : ℕ}

def tolerance (F : Type) [Fintype F] (a : ℝ) := a / 2^Fintype.card F

theorem conditional (A : Arr F (m+1) m) (p : Fin (m+1) → Dist F)
    (hp : ∀ i, Allowed M (p i)) {a : ℝ} (ha : 0 < a) (z : F) :
    |mass (joint p) (fun x => pm (add x A)) z - 1 / size F| ≤
      a + ind (Exceptional (M.bound (tolerance F a)) A) := by
  let f (x) := pm (add x A)
  let b := tolerance F a
  have hb : 0 < b := by unfold b tolerance; positivity
  obtain ⟨W,hW,all⟩ := periods (mass (joint p) f) hb
  by_cases h : W = ⊤
  · apply le_trans _ (le_add_of_nonneg_right (ind_nonneg _))
    apply close_mass
    intro s y
    have t := all s (by rw [h];exact AddSubgroup.mem_top s) y
    rw [show 2^Fintype.card F * b = a by unfold b tolerance;field_simp] at t
    exact t
  have e : Exceptional (M.bound b) A := by
    refine ⟨pre M W,pre_proper M W h,regular M p f b,?_,?_⟩
    · simpa only [Fintype.card_fin] using many_regular M p f hb
    intro i hi d hd
    exact hW _ (smooth M p f hp hb hi hd (d * co A i) (fun x u => co_update A i x u d))
  rw [yes e]
  have t : 1 ≤ size F := by unfold size;exact_mod_cast Fintype.card_pos (α:=F)
  have l := one_div_le_one_div_of_le zero_lt_one t
  have v := one_div_pos.mpr (size_pos F)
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

theorem uniform_limit (odd : (2:F) ≠ 0) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ L : Laws F n n, Valid M L → ∀ z : F,
      |mass (entries L) pm z - 1 / size F| ≤ a := by
  apply from_succ
  apply from_succ
  filter_upwards [exceptional_rare M odd (M.bound (tolerance F (a/2))) (half_pos ha)] with m h
  intro L hL z
  let p := entries (rest L)
  let u (A : Arr F (m+2) (m+1)) := mass (joint (L 0)) (fun x => pm (add x A)) z
  have w := avg_le p (fun A => conditional M A (L 0) (hL 0) (half_pos ha) z)
  rw [avg_add,avg_const] at w
  have t := h (rest L) (rest_valid hL)
  have g : mass (entries L) pm z = avg p u := split_entries L (fun A => ind (pm A = z))
  rw [g,← avg_const p (1 / size F),← avg_sub]
  refine (avg_abs _ _).trans (w.trans ?_)
  exact (add_le_add_right t _).trans_eq (add_halves a)
