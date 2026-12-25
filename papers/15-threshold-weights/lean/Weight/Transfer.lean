module

public import Weight.Tensor

@[expose] public section
noncomputable section
namespace Weight
open Finset
variable {G : Type} [DecidableEq G] {k : G → ℕ}

def weight (p : Mode k) (e : G → Bool) : ℝ := ∏ g ∈ groups p, signBit (e g)

theorem weight_abs (p : Mode k) (e : G → Bool) : |weight p e| ≤ 1 := by
  have h (v : Bool) : |signBit v| = 1 := by cases v <;> norm_num [signBit]
  rw [weight,Finset.abs_prod]
  simp [h]

variable [Fintype G]

def transfer (p t : Mode k) (f : (Slot k → Bool) → ℝ) : ℝ :=
  ∑ e, weight p e * f (test p t e)

def volume (p : Mode k) : ℝ := (2:ℝ) ^ (∑ g ∈ groups p, k g)

theorem transfer_add (p t : Mode k) (f h : (Slot k → Bool) → ℝ) (a : ℝ) :
    transfer p t (f + a • h) = transfer p t f + a * transfer p t h := by
  unfold transfer
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem transfer_formula (p t u : Mode k) :
    transfer p t (tensor u) =
      ∏ g : G, ∑ b : Bool, (if g ∈ groups p then signBit b else 1) *
        (if g ∈ groups u then factor u g (test p t (fun _ => b)) else 1) := by
  rw [Fintype.prod_sum]
  unfold transfer
  apply sum_congr rfl
  intro e _
  rw [prod_mul_distrib,prod_ite_mem,univ_inter]
  unfold weight tensor
  congr 1
  calc
    _ = ∏ g : G, (if g ∈ groups u then factor u g (test p t e) else 1) := by
      rw [prod_ite_mem,univ_inter]
    _ = _ := by
      apply prod_congr rfl
      intro g _
      rfl

theorem transfer_miss {p u : Mode k} (t : Mode k)
    (h : ¬groups p ⊆ groups u) : transfer p t (tensor u) = 0 := by
  obtain ⟨g,hg,hn⟩ := not_subset.mp h
  rw [transfer_formula]
  apply prod_eq_zero (mem_univ g)
  simp [hg,hn,signBit]

omit [Fintype G] in
theorem transfer_at {p u : Mode k} (t : Mode k) {g : G}
    (hg : g ∈ groups p) (hu : g ∈ groups u) :
    (∑ b : Bool, (if g ∈ groups p then signBit b else 1) *
        (if g ∈ groups u then factor u g (test p t (fun _ => b)) else 1)) =
    if label u g = label p g then (2:ℝ) ^ k g else 0 := by
  simp only [hg,hu,ite_true,factor,test_left p t _ hg]
  simpa only [Fintype.card_fin] using probe_signed (label p g) (label u g)

theorem transfer_off {p u : Mode k} (t : Mode k) (hp : Simple p) (hu : Simple u)
    (hc : (groups p).card = (groups u).card) (hn : u ≠ p) :
    transfer p t (tensor u) = 0 := by
  by_cases hs : groups p ⊆ groups u
  · have he := eq_of_subset_of_card_le hs hc.ge
    obtain ⟨g,hg,hl⟩ : ∃ g ∈ groups u, label u g ≠ label p g := by
      by_contra! h
      exact hn (mode_eq hu hp he.symm h)
    rw [transfer_formula]
    apply prod_eq_zero (mem_univ g)
    rw [transfer_at t (he.symm ▸ hg : g ∈ groups p) hg, ite_eq_right hl]
  · exact transfer_miss t hs

theorem transfer_on (p t : Mode k) :
    transfer p t (tensor p) =
      (2:ℝ) ^ (Fintype.card G - (groups p).card) * volume p := by
  rw [transfer_formula,← prod_sdiff (subset_univ (groups p))]
  congr 1
  · calc
      _ = ∏ _g ∈ univ \ groups p, (2:ℝ) := by
        apply prod_congr rfl
        intro g hg
        simp [(mem_sdiff.mp hg).2]
      _ = _ := by rw [prod_const,card_sdiff_of_subset (subset_univ _),card_univ]
  · unfold volume
    rw [← prod_pow_eq_pow_sum]
    apply prod_congr rfl
    intro g hg
    rw [transfer_at t hg hg,ite_eq_left rfl]

end Weight
