module
public import E.Uniform
public import Mathlib.Algebra.Field.ZMod

@[expose] public section
noncomputable section
namespace Expo
open Finset
open scoped Classical
variable {F : Type} [Field F] [Fintype F]

def coin (F : Type) [Field F] [Fintype F] (p : ℝ) (h : 0 ≤ p) (u : p ≤ 1) : Dist F where
  wt x := (1-p)*ind (x=0) + p*ind (x=1)
  pos _ := add_nonneg (mul_nonneg (by linarith) (ind_nonneg _)) (mul_nonneg h (ind_nonneg _))
  total := by simp [ind,sum_add_distrib]

theorem coin_coef {p : ℝ} (h : 0 ≤ p) (u : p ≤ 1) (χ : CharF F) :
    coef (coin F p h u) χ = (1-(p:ℂ))+(p:ℂ)*χ 1 := by
  simp [coef,coin,ind,apply_ite (Complex.ofReal),ite_mul,add_mul,sum_add_distrib,AddChar.map_zero_eq_one]

theorem short_arc (z : ℂ) (a : ‖z‖ = 1) (ne : z ≠ 1) : ‖1+z‖ < 2 := by
  have e := Complex.sq_norm z
  rw [a,Complex.normSq_apply] at e
  have b : z.re < 1 := by
    have v := Complex.re_le_norm z
    by_contra! w
    have f : z.re = 1 := by linarith
    have g : z.im = 0 := by rw [f] at e; nlinarith
    exact ne (Complex.ext f g)
  have g := Complex.sq_norm (1+z)
  rw [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im] at g
  nlinarith

theorem weighted_arc {z : ℂ} {p c : ℝ} (h : 0 ≤ p ∧ p ≤ 1) (a : ‖z‖ = 1) (b : ‖1+z‖ ≤ 2-c) :
    ‖1-(p:ℂ)+(p:ℂ)*z‖ ≤ 1-c*min p (1-p) := by
  let d := min p (1-p)
  · have t : 0 ≤ d := le_min h.1 (sub_nonneg.mpr h.2)
    have f : 0 ≤ p-d := sub_nonneg.mpr (min_le_left _ _)
    have g : 0 ≤ 1-p-d := sub_nonneg.mpr (min_le_right _ _)
    rw [show 1-(p:ℂ)+(p:ℂ)*z = ((1-p-d:ℝ):ℂ) + ((p-d:ℝ):ℂ)*z + (d:ℂ)*(1+z)
      by push_cast; ring]
    apply (norm_add_le _ _).trans
    apply (add_le_add_left (norm_add_le _ _) _).trans
    rw [norm_mul,norm_mul,a,mul_one,Complex.norm_real,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg t,
      abs_of_nonneg f,abs_of_nonneg g]
    change _ ≤ 1-c*d
    linarith [mul_le_mul_of_nonneg_left b t]

variable (q : ℕ) [Fact q.Prime]

theorem prime_test (χ : CharF (ZMod q)) (h : χ ≠ 0) : χ 1 ≠ 1 := by
  intro e
  apply h
  apply AddChar.ext
  intro x
  have y := χ.map_nsmul_eq_pow x.val (1 : ZMod q)
  rw [e,one_pow,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val] at y
  exact y

theorem coin_gap :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ χ : CharF (ZMod q), χ ≠ 0 → ‖1+χ 1‖ ≤ 2-c := by
  let f (χ : CharF (ZMod q)) := if χ=0 then (1:ℝ) else min 1 (2 - ‖1 + χ 1‖)
  obtain ⟨w,_,l⟩ := exists_min_image univ f univ_nonempty
  refine ⟨f w,?_,?_,?_⟩
  · unfold f
    split
    · norm_num
    rename_i ne
    exact lt_min zero_lt_one (sub_pos.mpr (short_arc _ (w.norm_apply _) (prime_test q w ne)))
  · simpa [f] using l 0 (mem_univ _)
  intro χ ne
  have a := l χ (mem_univ _)
  simp only [f,ne,↓reduceIte] at a
  exact le_sub_comm.mpr (a.trans (min_le_right _ _))

theorem coin_ok {c p : ℝ} (h : 0 < p) (u : p < 1) (hc : 0 < c) (le : c ≤ 1)
    (w : ∀ χ : CharF (ZMod q), χ ≠ 0 → ‖1+χ 1‖ ≤ 2-c) :
    ∃ M : Mix (ZMod q), M.t = c*min p (1-p) ∧ Allowed M (coin (ZMod q) p h.le u.le) := by
  have s : 0 < min p (1-p) := lt_min h (sub_pos.mpr u)
  have d : c * min p (1-p) ≤ min p (1-p) := mul_le_of_le_one_left s.le le
  have t := d.trans (min_le_left _ _)
  have r := d.trans (min_le_right _ _)
  refine ⟨⟨_,mul_pos hc s,t.trans u.le⟩,rfl,?_,?_⟩
  · intro a
    simp only [coin,Mix.rho]
    by_cases e : a=0
    · rw [yes e,no (show a≠1 by simp [e])]; linarith
    rw [no e]
    by_cases v : a=1
    · rw [yes v];linarith
    rw [no v];linarith
  intro χ ne
  rw [coin_coef]
  exact weighted_arc ⟨h.le,u.le⟩ (χ.norm_apply _) (w χ ne)
