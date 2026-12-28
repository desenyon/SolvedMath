module
public import R.Stability

@[expose] public section
noncomputable section
namespace Ratios
open Finset
variable {ι : Type} [Fintype ι]

def level (z : Ker ι) (t : ℝ) : Ker ι := fun i j => if t ≤ z i j then 1 else 0

theorem level_sum (z : Ker ι) (t : ℝ)
    (hz : ∀ i j, z i j = z j i)
    (ht : ∀ i j k, t ≤ z i k → t ≤ z j k → t ≤ z i j)
    (L : Ker ι →ₗ[ℝ] ℝ) (hL : ∀ f : ι → ℝ, Binary f → L (fun i j => f i*f j) ≤ 0) :
    L (level z t) ≤ 0 := by
  let s (i : ι) := univ.filter fun k => t ≤ z i k
  let b (k : ι) := fun i => level z t i k
  let c (k : ι) := (#(s k) : ℝ)⁻¹
  have bin (k : ι) : Binary (b k) := by
    intro i
    simp only [b, level]
    split <;> simp
  have key (i k : ι) (hik : t ≤ z i k) : s i = s k := by
    ext j
    simp only [s, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      exact ht _ _ i (hz i k ▸ hik) (hz i j ▸ h)
    · intro h
      exact ht _ _ k hik (hz k j ▸ h)
  have e : level z t = ∑ k, c k • (fun i j => b k i * b k j) := by
    funext i j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b, level]
    by_cases h : t ≤ z i j
    · have eq : ∀ k, c k * ((if t ≤ z i k then (1:ℝ) else 0) *
          (if t ≤ z j k then (1:ℝ) else 0)) = if t ≤ z i k then c i else 0 := by
        intro k
        by_cases hk : t ≤ z i k
        · have hj : t ≤ z j k := ht _ _ i (hz i j ▸ h) (hz i k ▸ hk)
          simp [hk, hj, c, key i k hk]
        · simp [hk]
      have hn : (0:ℝ) < #(s i) := by
        exact_mod_cast (card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩ : 0 < #(s i))
      simp_rw [eq]
      rw [ite_eq_left h, ← sum_filter, sum_const, nsmul_eq_mul]
      exact (mul_inv_cancel₀ hn.ne').symm
    · rw [ite_eq_right h]
      symm
      apply sum_eq_zero
      intro k _
      by_cases hk : t ≤ z i k
      · have hj : ¬t ≤ z j k := fun hj => h (ht i j k hk hj)
        simp [hj]
      · simp [hk]
  rw [e, map_sum]
  apply sum_nonpos
  intro i _
  rw [map_smul, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ c i from inv_nonneg.mpr (Nat.cast_nonneg _)) (hL _ (bin i))

def mass (ι : Type) [Fintype ι] : Ker ι →ₗ[ℝ] ℝ where
  toFun z := ∑ i, ∑ j, z i j
  map_add' f g := by simp [sum_add_distrib]
  map_smul' c f := by simp [mul_sum]

theorem mass_mono {x y : Ker ι} (h : ∀ i j, x i j ≤ y i j) :
    mass ι x ≤ mass ι y :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => h i j

theorem mass_gap {x y : Ker ι} (h : ∀ i j, y i j ≤ x i j)
    (i j : ι) (he : y i j + 1 ≤ x i j) :
    1 ≤ mass ι x - mass ι y := by
  rw [← map_sub]
  have hn (a b : ι) : 0 ≤ (x-y) a b := sub_nonneg.mpr (h a b)
  refine le_trans (show (1:ℝ) ≤ (x-y) i j from le_sub_iff_add_le'.mpr he) ?_
  exact (single_le_sum (f := fun b => (x-y) i b) (fun b _ => hn i b) (mem_univ j)).trans
    (single_le_sum (f := fun a => ∑ b, (x-y) a b)
      (fun a _ => sum_nonneg fun b _ => hn a b) (mem_univ i))

theorem layer_linear {α : Type} [Fintype α] (L : (α → ℝ) →ₗ[ℝ] ℝ)
    (z : α → ℝ) (hz : ∀ i, 0 ≤ z i)
    (h : ∀ t : ℝ, 0 < t → L (fun i => if t ≤ z i then 1 else 0) ≤ 0) :
    L z ≤ 0 := by
  let S := univ.filter fun i => 0 < z i
  by_cases hn : S.Nonempty
  · obtain ⟨a,ha,hl⟩ := exists_min_image S z hn
    have hp : 0 < z a := (mem_filter.mp ha).2
    let w := fun i => max (z i - z a) 0
    have hw : ∀ i, 0 ≤ w i := fun i => le_max_right _ _
    have hlt : #{i | 0 < w i} < #S := by
      refine card_lt_card ⟨fun i hi => mem_filter.mpr ⟨mem_univ _,?_⟩, ?_⟩
      · have he := (mem_filter.mp hi).2
        simp only [w, lt_max_iff, lt_self_iff_false, or_false] at he
        linarith
      · intro hh
        have hbad := (mem_filter.mp (hh ha)).2
        simp [w] at hbad
    have h' : ∀ t : ℝ, 0 < t → L (fun i => if t ≤ w i then 1 else 0) ≤ 0 := by
      intro t ht
      have e (i : α) : t ≤ w i ↔ t + z a ≤ z i := by
        simp only [w, le_max_iff, not_le.mpr ht, or_false, le_sub_iff_add_le]
      simp_rw [e]
      exact h _ (by linarith)
    have ih := layer_linear L w hw h'
    have ez : z = w + z a • (fun i => if z a ≤ z i then 1 else 0) := by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w]
      by_cases hx : z a ≤ z i
      · rw [ite_eq_left hx, max_eq_left (sub_nonneg.mpr hx)]; ring
      · have h0 : z i = 0 := le_antisymm (le_of_not_gt fun hi =>
          hx (hl i (mem_filter.mpr ⟨mem_univ _,hi⟩))) (hz i)
        rw [ite_eq_right hx,h0,max_eq_right (by linarith)]; ring
    rw [ez, map_add, map_smul, smul_eq_mul]
    exact add_nonpos ih (mul_nonpos_of_nonneg_of_nonpos hp.le (h _ hp))
  · have e : z = 0 := by
      funext i
      exact le_antisymm (le_of_not_gt fun hi => hn ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩) (hz i)
    rw [e, map_zero]
termination_by #{i | 0 < z i}
decreasing_by exact hlt
