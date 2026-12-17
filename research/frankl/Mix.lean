import Separate

/-! Eliminate one coordinate at a time. The same distribution will
work simultaneously against all admissible row weights. -/
open Finset
namespace Frankl
noncomputable section
variable {W V : Type} [DecidableEq V] {C : W → Prop} {f : W → V → ℝ}

def ConeOfTests (C : W → Prop) (f : W → V → ℝ) : Prop :=
  ∀ u v, C u → C v → ∀ a b : ℝ, 0 < a → 0 < b →
    ∃ w, C w ∧ ∀ y, f w y = a*f u y + b*f v y

def payoff (s : Finset V) (p : V → ℝ) (f : W → V → ℝ) (w : W) : ℝ :=
  ∑ y ∈ s, p y * f w y

omit [DecidableEq V] in
theorem ConeOfTests.restrict (h : ConeOfTests C f) (x : V) :
    ConeOfTests (fun w => C w ∧ f w x < 0) f := by
  rintro u v ⟨hu,lu⟩ ⟨hv,lv⟩ a b ha hb
  obtain ⟨w,hw,e⟩ := h u v hu hv a b ha hb
  exact ⟨w,⟨hw,(e x).trans_lt (add_neg (mul_neg_of_pos_of_neg ha lu)
    (mul_neg_of_pos_of_neg hb lv))⟩,e⟩

omit [DecidableEq V] in
theorem ConeOfTests.pair (h : ConeOfTests C f) (x : V) (s : Finset V) (p : V → ℝ) :
    Combine C (fun w => f w x) (payoff s p f) := by
  intro u v hu hv a b ha hb
  obtain ⟨w,hw,e⟩ := h u v hu hv a b ha hb
  refine ⟨w,hw,e x,?_⟩
  unfold payoff
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  rw [e]
  ring

theorem ConeOfTests.mix (s : Finset V) (h : ConeOfTests C f) (ne : ∃ w, C w)
    (wins : ∀ w, C w → ∃ y ∈ s, 0 ≤ f w y) :
    ∃ p : V → ℝ, (∀ y, 0 ≤ p y) ∧ 0 < ∑ y ∈ s, p y ∧
      ∀ w, C w → 0 ≤ payoff s p f w := by
  induction s using Finset.induction_on generalizing C with
  | empty =>
    obtain ⟨w,hw⟩ := ne
    obtain ⟨y,hy,_⟩ := wins w hw
    exact False.elim (notMem_empty y hy)
  | @insert x s hx ih =>
    by_cases loss : ∃ w, C w ∧ f w x < 0
    · have next : ∀ w, C w ∧ f w x < 0 → ∃ y ∈ s, 0 ≤ f w y := by
        rintro w ⟨hw,d⟩
        obtain ⟨y,hy,l⟩ := wins w hw
        rcases mem_insert.mp hy with rfl|hy'
        · exact False.elim (d.not_ge l)
        exact ⟨y,hy',l⟩
      obtain ⟨p,hp,sp,g⟩ := ih (h.restrict x) loss next
      obtain ⟨k,hk,win⟩ := tilt (h.pair x s p) (fun w hw d => g w ⟨hw,d⟩) loss
      let q y := if y = x then k else p y
      have e {y} (hy : y ∈ s) : q y = p y := by
        have n : y ≠ x := by rintro rfl; exact hx hy
        simp [q,n]
      have qx : q x = k := by simp [q]
      refine ⟨q,fun y => by unfold q; split; exact hk;exact hp _,?_,?_⟩
      · rw [sum_insert hx,qx,sum_congr (s₂ := s) rfl (fun _ hy => e hy)]
        exact add_pos_of_nonneg_of_pos hk sp
      intro w hw
      unfold payoff
      rw [sum_insert hx,qx,sum_congr (s₂ := s) rfl (fun y hy =>
        congrArg (fun t => t * f w y) (e hy))]
      exact win w hw
    push Not at loss
    refine ⟨fun y => if x = y then 1 else 0,fun y => by dsimp;split <;> simp,?_,?_⟩
    · simp
    intro w hw
    simpa [payoff,ite_mul] using loss w hw

theorem ConeOfTests.distribution (s : Finset V) (h : ConeOfTests C f) (ne : ∃ w, C w)
    (wins : ∀ w, C w → ∃ y ∈ s, 0 ≤ f w y) :
    ∃ p : V → ℝ, (∀ y, 0 ≤ p y) ∧ (∑ y ∈ s, p y) = 1 ∧
      ∀ w, C w → 0 ≤ ∑ y ∈ s, p y * f w y := by
  obtain ⟨p,hp,hz,g⟩ := h.mix s ne wins
  let z := ∑ y ∈ s, p y
  refine ⟨fun y => z⁻¹ * p y,fun y => mul_nonneg (inv_nonneg.mpr hz.le) (hp y),?_,?_⟩
  · rw [← mul_sum]
    exact inv_mul_cancel₀ hz.ne'
  intro w hw
  simp only [mul_assoc,← mul_sum]
  exact mul_nonneg (inv_nonneg.mpr hz.le) (g w hw)
end
end Frankl
