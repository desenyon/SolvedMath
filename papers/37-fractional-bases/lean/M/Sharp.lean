module
public import M.Example

@[expose] public section
noncomputable section
namespace Bases
open Equiv Finset Matrix Real
open scoped ComplexOrder

abbrev cyclic (n : ℕ) := Multiplicative (ZMod n)
abbrev site (m : ℕ) := cyclic m × cyclic 2

theorem cyclic_card (n : ℕ) [NeZero n] : Fintype.card (cyclic n) = n :=
  (Fintype.card_multiplicative _).trans (ZMod.card _)

theorem site_card (m : ℕ) [NeZero m] : Fintype.card (site m) = m*2 :=
  (Fintype.card_prod _ _).trans (congrArg₂ (· * ·) (cyclic_card m) (cyclic_card 2))

theorem sharp_scalar (m : ℕ) [NeZero m] (r : ℝ) :
    ((2:ℝ)^m) ^ (r * (1 / ((m:ℝ)*2))) = (2:ℝ) ^ (r/2) := by
  have h : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  field_simp

theorem sharp (m : ℕ) [NeZero m] :
    ∃ (A : Matrix (site m) (site m) ℂ) (c : site m →* Perm (site m)) (s : Finset (site m)),
      A.PosSemidef ∧ (∀ i, A i i = 1) ∧ Transitive c ∧
      Determines (fun g i => c g i) s ∧ s.card = 1 ∧
      A.permanent.re = 2 ^ m ∧ absSum A c = 2 ∧
      (∀ p : ℕ, 0 < p → (∏ i, ∑ j, ‖A i j‖ ^ p) = A.permanent.re ^ 2) ∧
      absSum A c = A.permanent.re ^ (2 * (s.card / (Fintype.card (site m):ℝ))) ∧
      ∀ r : ℝ, r < 2 →
        A.permanent.re ^ (r * (s.card / (Fintype.card (site m):ℝ))) < absSum A c := by
  let A := pairs (cyclic m) (cyclic 2)
  have he : A.permanent.re = 2 ^ m := by
    unfold A
    rw [pairs_per _ _ (cyclic_card 2),cyclic_card]
    norm_cast
  have hz : absSum A (shifts (site m)) = 2 := pairs_abs _ _ (cyclic_card 2)
  refine ⟨A,shifts _,{1},pairs_psd _ _,fun i => by simp [A,pairs],
    shifts_trans _,shifts_base _,card_singleton _,he,hz,
    fun _ hp => pairs_row _ _ (cyclic_card 2) hp,?_,?_⟩
  · rw [hz,he,card_singleton,site_card,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,sharp_scalar]
    norm_num
  · intro r hr
    rw [hz,he,card_singleton,site_card,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,sharp_scalar]
    exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2)
      (by linarith : r/2 < 1)).trans_eq (Real.rpow_one _)

end Bases
