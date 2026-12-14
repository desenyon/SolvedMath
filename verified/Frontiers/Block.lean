import Frontiers.Attain
noncomputable section
namespace Four
open Finset Stars
abbrev B5 := Fin 5
abbrev BV5 := B5 ⊕ B5
def block : Host BV5 (B5 × B5) where
  a e := .inl e.1
  b e := .inr e.2
  loopless _ := by simp
  simple e f h := by
    have a := Set.ext_iff.mp h (Sum.inl e.1)
    have b := Set.ext_iff.mp h (Sum.inr e.2)
    simp at a b
    exact Prod.ext a b

def leftSet : Finset BV5 := univ.image Sum.inl
def rightSet : Finset BV5 := univ.image Sum.inr
lemma lc : leftSet.card = 5 := by decide +kernel
lemma out : Sum.inr (0:B5) ∉ leftSet := by simp [leftSet]

lemma block_av :
    av (W block) = av (fun x => L leftSet (Sum.inr 0) x ^ 5) := by
  rw [← replaceAvg rightSet]
  apply Stars.cong;intro x
  let g (y : Label) := ∏ i : B5, K (x (Sum.inl i)) y
  let p : BV5 → Label → ℝ := Sum.elim (fun _ _ => 1) (fun _ => g)
  have z : L leftSet (.inr 0) x = av g := by
    unfold L;rw [lc]
    apply Stars.cong;intro y
    simp [bias,Y,leftSet,prod_image,Function.Injective.injOn Sum.inl_injective,g]
  have m (y : BV5 → Label) : W block (Four.mix rightSet x y) = ∏ i, p i (y i) := by
    unfold W
    rw [Fintype.prod_prod_type,prod_comm,Fintype.prod_sum_type]
    simp [p,g,block,Four.mix,rightSet]
  simp_rw [m,label_av p,z]
  rw [Fintype.prod_sum_type]
  simp [p,B5]

lemma block_exact : (2:ℝ)^25 * ((5/8:ℝ)^10 * av (W block)) = 384080 := by
  rw [block_av,fifth_moment _ _ out,lc]
  have e : mom false 5 1 1 = 4027370700800 := by decide +kernel
  rw [show (5 == (4:ℕ)) = false by decide,e];norm_num

theorem block_count : Palette.count Bool 3 block = 384080 := by
  have d : ∀ i, (block.inc univ i).card = 5 := by decide +kernel
  have e := five_lower block d (by
    rintro (i|i)
    · right;intro j _;simp [block]
    · left;intro j h;simpa [Host.inc,block] using h)
  rw [show Fintype.card (B5 × B5) = 25 by simp [B5],
    show Fintype.card BV5 = 10 by simp [BV5,B5],block_exact] at e
  apply le_antisymm
  · have b := sharp_upper block
    rw [show Fintype.card BV5 = 10 by simp [BV5,B5]] at b
    exact le_of_pow_le_pow_left₀ (by decide : 10 ≠ (0:ℕ)) (Nat.zero_le _) b
  exact_mod_cast e

theorem multiple_lower (n : ℕ) : (384080:ℕ)^n ≤ Palette.M Bool 3 (10*n) := by
  induction n with
  | zero => exact Palette.one_le Bool 3 _
  | succ n ih =>
    have h : 384080 ≤ Palette.M Bool 3 10 := by
      apply le_csSup (Palette.bounded _ _ _)
      exact ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,block,
        by simp [BV5,B5],block_count⟩
    rw [Nat.mul_succ,Nat.pow_succ]
    exact (Nat.mul_le_mul ih h).trans (Palette.combine _ _ _ _)

theorem exact_multiple (n : ℕ) : Palette.M Bool 3 (10*n) = 384080^n := by
  refine le_antisymm ?_ (multiple_lower n)
  apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0) (Nat.zero_le _)
  rw [←pow_mul,Nat.mul_comm n 10]; exact extremal_upper _

open Filter Topology
theorem growth : Tendsto (fun n : ℕ => (Palette.M Bool 3 n : ℝ)^(1/(n:ℝ))) atTop
    (𝓝 ((384080:ℝ)^(1/10:ℝ))) := by
  have m : Tendsto (fun n : ℕ => 10*n) atTop atTop := by
    apply tendsto_atTop_mono (f:=fun n : ℕ => n) _ tendsto_id
    intro n;simp only;omega
  have a := (Palette.limit Bool 3).comp m
  have b : Palette.B Bool 3 = (384080:ℝ)^(1/10:ℝ) := by
    apply tendsto_nhds_unique a
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simp only [Function.comp_apply,Palette.rate,exact_multiple,Nat.cast_pow,
      Nat.cast_mul,Nat.cast_ofNat]
    rw [← Real.rpow_natCast_mul (by norm_num)]
    congr 1
    field_simp
  rw [← b]
  exact Palette.limit Bool 3
end Four
