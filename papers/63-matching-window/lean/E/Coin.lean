module
public import E.Model
public import Mathlib.Algebra.Field.ZMod

@[expose] public section
noncomputable section
namespace Expo
open Finset Real Filter
open scoped Classical Topology
variable {F : Type} [Field F] [Fintype F]

def coin (F : Type) [Field F] [Fintype F] (p : ℝ) (h : 0 ≤ p) (u : p ≤ 1) : Dist F where
  wt x := (1-p)*ind (x=0) + p*ind (x=1)
  pos _ := add_nonneg (mul_nonneg (by linarith) (ind_nonneg _)) (mul_nonneg h (ind_nonneg _))
  total := by simp [ind,sum_add_distrib]

variable (q : ℕ) [Fact q.Prime]

theorem prime_test (χ : CharF (ZMod q)) (h : χ ≠ 0) : χ 1 ≠ 1 := by
  intro e
  apply h
  apply AddChar.ext
  intro x
  have y := χ.map_nsmul_eq_pow x.val (1 : ZMod q)
  rw [e,one_pow,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val] at y
  exact y

theorem loss_pos (χ : CharF (ZMod q)) (h : χ ≠ 0) : 0 < loss χ 1 := by
  have a := Complex.sq_norm (χ 1)
  rw [χ.norm_apply,Complex.normSq_apply] at a
  by_contra! w
  have e : (χ 1).re = 1 := by unfold loss at w;linarith [Complex.re_le_norm (χ 1),χ.norm_apply 1]
  have b : (χ 1).im = 0 := by rw [e] at a;nlinarith
  exact prime_test q χ h (Complex.ext e b)

theorem arc_exists : ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ Arc (ZMod q) c := by
  let f (χ : CharF (ZMod q)) := if χ=0 then (1/4:ℝ) else loss χ 1/256
  obtain ⟨v,_,l⟩ := exists_min_image univ f univ_nonempty
  refine ⟨f v,?_,?_,?_⟩
  · unfold f
    split
    · norm_num
    rename_i ne
    exact div_pos (loss_pos q _ ne) (by norm_num)
  · simpa [f] using l 0 (mem_univ _)
  intro χ ne
  have a := l χ (mem_univ _)
  rw [show f χ = loss χ 1 /256 by simp [f,ne]] at a
  linarith only [a]

theorem prime_odd (a : 2 < q) : (2 : ZMod q) ≠ 0 := by
  intro e
  have w := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using e)
  exact (not_le.mpr a) (Nat.le_of_dvd (by omega) w)
