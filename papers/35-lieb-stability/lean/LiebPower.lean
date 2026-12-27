module
public import M.Transfer
public import M.Phases

@[expose] public section
noncomputable section
namespace Modulus
open Matrix Finset Complex Sum Equiv
open scoped ComplexConjugate ComplexOrder

def labels (p : ℕ) (hp : 0 < p) : Option (Fin (p-1)) ≃ Fin p :=
  Fintype.equivOfCardEq (by simp; omega)

/-- The uniform real quartic bound, also allowing singleton blocks. -/
theorem real_quartic (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    ∃ c : ℝ, 0 < c ∧ ∀ H : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ,
      H.PosSemidef → (∀ i, H i i = 1) →
      c * (∑ i, ∑ j, ‖H (inl i) (inr j)‖ ^ 2)^2 ≤
        H.permanent - (H.submatrix inl inl).permanent * (H.submatrix inr inr).permanent := by
  let : NeZero p := ⟨hp.ne'⟩
  exact transfer (labels p hp) (labels q hq) (real_power _ _) (real_power _ _)

theorem complex_power (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    ∃ c : ℝ, 0 < c ∧ ∀ H : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ,
      H.PosSemidef → (∀ i, H i i = 1) →
      c * (∑ i, ∑ j, ‖H (inl i) (inr j)‖ ^ 2)^(max p q) ≤
        (H.permanent - (H.submatrix inl inl).permanent *
          (H.submatrix inr inr).permanent).re := by
  let : NeZero p := ⟨hp.ne'⟩
  have hl : Fintype.card (Option (Fin (p-1))) ≤ max p q := by simp; omega
  have hr : Fintype.card (Option (Fin (q-1))) ≤ max p q := by simp; omega
  exact transfer (labels p hp) (labels q hq)
    ((power ℂ _ _).raise hl) ((power ℂ _ _).raise hr)

variable {K D : Type} [Fintype K] [DecidableEq K] [Fintype D]
theorem full_norm (F : (K → D) → ℂ) :
    (Fintype.card (Perm K):ℂ) * symmSum F =
    ↑(∑ x, Complex.normSq (project id F x)) := by
  rw [symmSum,←pull id F _ (fun t x => full_invariant F t x),pairingSum,ofReal_sum]
  apply sum_congr rfl
  intro x _
  rw [mul_comm,Complex.mul_conj]

theorem gram_real (V : K → D → ℂ) :
    (gram V).permanent.im = 0 ∧ 0 ≤ (gram V).permanent.re := by
  have h := full_norm (word V)
  have hn : (0:ℝ) ≤ ∑ x, Complex.normSq (project id (word V) x) := sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  have hp : 0 < (Fintype.card (Perm K) : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [mul_im,mul_re,natCast_im,natCast_re,ofReal_im,ofReal_re,zero_mul,sub_zero,
    add_zero] at hr hi
  rw [gram_sum]
  exact ⟨(mul_eq_zero.mp hi).resolve_left hp.ne',nonneg_of_mul_nonneg_right (hr.symm ▸ hn) hp⟩

theorem psd_permanent {H : Matrix K K ℂ} (h : H.PosSemidef) :
    H.permanent.im = 0 ∧ 0 ≤ H.permanent.re := by
  obtain ⟨V,rfl⟩ := factor_psd h
  exact gram_real V

def threshold (𝕜 : Type) [RCLike 𝕜] (p q k : ℕ) : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∀ H : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜,
    H.PosSemidef → (∀ i, H i i = 1) →
      c * (Real.sqrt (mass (H.submatrix inl inr)))^k ≤ gap H) ∧
  (∀ β : ℝ, 0 ≤ β → β < k → ∀ c : ℝ, 0 < c →
    ∃ H : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜, H.PosSemidef ∧ (∀ i, H i i = 1) ∧
      0 < mass (H.submatrix inl inr) ∧
      gap H < c * (Real.sqrt (mass (H.submatrix inl inr)))^β)

theorem threshold_of_bounds {𝕜 : Type} [RCLike 𝕜] {p q r : ℕ}
    (h : ∃ c : ℝ, 0 < c ∧ ∀ H : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) 𝕜,
      H.PosSemidef → (∀ i, H i i = 1) → c * mass (H.submatrix inl inr)^r ≤ gap H)
    (g : failsBelow 𝕜 (Fin p) (Fin q) r) : threshold 𝕜 p q (2*r) := by
  constructor
  · obtain ⟨c,hc,hh⟩ := h
    refine ⟨c,hc,?_⟩
    intro H hp hd
    rw [pow_mul,Real.sq_sqrt (mass_nn _)]
    exact hh H hp hd
  · intro β hβ hk c hc
    push_cast at hk
    obtain ⟨H,hp,hd,hm,he⟩ := g (1/2 * β) (by positivity) (by linarith) c hc
    refine ⟨H,hp,hd,hm,?_⟩
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hm.le]
    exact he

theorem real_threshold (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) : threshold ℝ p q 4 :=
  threshold_of_bounds (real_quartic p q (by omega) (by omega)) (real_sharp p q (by omega) hq)

theorem complex_threshold (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    threshold ℂ p q (2 * max p q) :=
  threshold_of_bounds (complex_power p q hp hq) (complex_sharp p q hp hq)

end Modulus
