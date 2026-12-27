module
public import M.Comparison

@[expose] public section
noncomputable section
namespace Modulus
open Equiv Finset Matrix Real
variable {I D : Type} [Fintype I] [LinearOrder I] [Fintype D] [Nonempty D]
  {V : I × Bool → D → ℂ}

omit [Fintype I] [Nonempty D] [LinearOrder I] in
theorem modulus_one {A : Type} [DecidableEq A] {V : A × Bool → D → ℂ} (h : frame V) (he : gram V = 1) : modulusP (gram V) = 1 := by
  ext i j : 1
  by_cases e : i = j
  · subst j; rw [mod_diag h,one_apply_eq]
  rw [one_apply_ne e]
  change ‖outerP _ _ _‖ = _
  rw [outerP_expr,he]
  simp [e]

def estimate {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] (V : A × Bool → B → ℂ) :=
  (modulusP (gram V)).permanent ≤ (gram V).permanent.re ∧
  ((gram V).permanent.re ≤ (modulusP (gram V)).permanent → gram V = 1)

theorem isolated_end (h : frame V) (ind : InductivePairs V)
    (he : (gram V).permanent.re ≤ (modulusP (gram V)).permanent)
    (i : I) (hi : ∀ j, i ≠ j → modulusP (gram V) i j = 0)
    (hs : estimate (singletonRest V i)) : gram V = 1 := by
  have e : (modulusP (gram (singletonRest V i))).permanent = (modulusP (gram V)).permanent :=
    isolated h.cor i hi
  have ha := hs.2 ((point_split h i).trans (he.trans_eq e.symm))
  have ho : frame (singletonRest V i) := h.select (fun k : Rest (point i) => k.val)
  rw [modulus_one ho ha,permanent_one] at e
  exact h.identity ind (he.trans_eq e.symm)

def GaussianFloor (D : Type) [Fintype D] :=
  ∀ (K : Type) [Fintype K] [DecidableEq K] (W : K → D → ℂ) (x : K → ℝ),
    (∀ i, gram W i i = 1) → (∀ i, 0 < x i) → Balanced W x →
      0 < (gram W).permanent.re ∧ ∑ i, ordinate (x i) ≤ 2*log (gram W).permanent.re

theorem frame_step (hf : GaussianFloor D) (h : frame V)
    (ind : InductivePairs V) (hs : ∀ i, estimate (singletonRest V i)) : estimate V := by
  have hid : (gram V).permanent.re ≤ (modulusP (gram V)).permanent → gram V = 1 := by
    intro he
    cases isEmpty_or_nonempty I with
    | inl hh =>
      ext i j : 1
      exact isEmptyElim i.1
    | inr hh =>
      by_cases hn : NoIsolates (modulusP (gram V))
      · obtain ⟨x,hx,hb,hc⟩ := comparison h hn (h.minors ind he)
        have hu : ∀ k, gram V k k = 1 := by
          rintro ⟨i,a⟩
          rw [h.entry,ite_eq_left rfl]
        obtain ⟨hp,hl⟩ := hf _ V x hu hx hb
        linarith [log_le_log hp he]
      · unfold NoIsolates at hn
        push Not at hn
        obtain ⟨i,hi⟩ := hn
        exact isolated_end h ind he i (fun j ne => le_antisymm (hi _ ne) (h.cor.nn _ _)) (hs i)
  refine ⟨?_,hid⟩
  by_contra! he
  have e := hid he.le
  rw [modulus_one h e,e,permanent_one,permanent_one,Complex.one_re] at he
  exact (lt_irrefl _ he)

theorem via_floor (hf : GaussianFloor D) (h : frame V) : estimate V := by
  suffices ∀ n : ℕ, ∀ (J : Type) [Fintype J] [LinearOrder J],
      Fintype.card J = n → ∀ W : J × Bool → D → ℂ, frame W → ∀ dec : DecidableEq J, @estimate J D _ dec _ W from
    this _ I rfl V h inferInstance
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro J _ _ hn W hw dec
    subst n
    rw [show dec = (fun a b : J => LinearOrder.toDecidableEq a b) from Subsingleton.elim _ _]
    clear dec
    apply frame_step hf hw
    · intro i j ne
      have e := splitOff (pick i j) (pick_inj ne)
      exact (ih _ (card_drop e) (Rest (pick i j)) rfl (pairRest W i j) (hw.select (fun k : Rest (pick i j) => k.val)) (fun a b => Subtype.instDecidableEq a b)).1
    · intro i
      have e := splitOff (point i) (point_inj i)
      exact ih _ (card_drop e) (Rest (point i)) rfl (singletonRest W i) (hw.select (fun k : Rest (point i) => k.val)) (fun a b => Subtype.instDecidableEq a b)

end Modulus
