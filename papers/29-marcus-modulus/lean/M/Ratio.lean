module
public import M.Weights

@[expose] public section
noncomputable section
namespace Modulus
open Equiv Finset Matrix Sum

def pick {I : Type} (i j : I) (b : Bool) := if b then j else i

theorem pick_inj {I : Type} {i j : I} (h : i ≠ j) : Function.Injective (pick i j) := by
  intro a b
  cases a <;> cases b <;> simp [pick,h,h.symm]

variable {I J K : Type}

abbrev Rest (f : K → I) := {i : I // i ∉ Set.range f}

def splitOff [Fintype K] [DecidableEq I] (f : K → I) (hf : Function.Injective f) :
    K ⊕ Rest f ≃ I :=
  (sumCongr (Equiv.ofInjective f hf) (Equiv.refl (Rest f))).trans
    (Equiv.sumCompl (fun i => i ∈ Set.range f))

@[simp] theorem split_off_left [Fintype K] [DecidableEq I] (f : K → I)
    (hf : Function.Injective f) (k : K) : splitOff f hf (inl k) = f k := rfl

@[simp] theorem split_off_right [Fintype K] [DecidableEq I] (f : K → I)
    (hf : Function.Injective f) (k : Rest f) : splitOff f hf (inr k) = k.val := rfl

theorem card_drop [Fintype I] [Fintype J] [Fintype K] [Nonempty K] (e : K ⊕ J ≃ I) :
    Fintype.card J < Fintype.card I := by
  rw [←Fintype.card_congr e,Fintype.card_sum]
  exact Nat.lt_add_of_pos_left Fintype.card_pos

variable [Fintype I] [LinearOrder I] {C : Matrix I I ℝ}

def NoIsolates (C : Matrix I I ℝ) := ∀ i, ∃ j, i ≠ j ∧ 0 < C i j

def Minors (C : Matrix I I ℝ) := ∀ i j : I, i ≠ j →
  (1+C i j)^2 * (C.submatrix (fun k : Rest (pick i j) => k.val) Subtype.val).permanent ≤ C.permanent

theorem Cor.regular (h : Cor C) (hn : NoIsolates C) (he : Minors C) : h.law.Regular := by
  have aux {i j : I} (ne : i ≠ j) :
      h.law.swapP i j ≤ h.law.fixedP i j ∧ h.law.fixedP i j + 3*h.law.swapP i j ≤ 1 := by
    let e := splitOff (pick i j) (pick_inj ne)
    let B := C.submatrix (e ∘ inr) (e ∘ inr)
    have hb : Cor B :=
      ⟨fun _ => h.diag _,fun _ _ => h.nn _ _,fun _ _ => h.sym _ _,fun _ _ => h.le _ _⟩
    have hd : h.law.fixedP i j = B.permanent / C.permanent := by
      have g := h.law_pair e 1
      rw [Fintype.prod_bool] at g
      simp only [Perm.one_apply,h.diag,one_mul] at g
      exact g
    have ht : h.law.swapP i j = (C i j)^2*B.permanent/C.permanent := by
      have g := h.law_pair e (swap false true)
      rw [Fintype.prod_bool,swap_apply_left,swap_apply_right] at g
      change h.law.swapP i j = C j i*C i j*B.permanent/C.permanent at g
      rw [h.sym j i,←sq] at g
      exact g
    rw [hd,ht]
    have h1 := h.nn i j
    have h2 := h.le i j
    have ha : (1+C i j)^2 * B.permanent ≤ C.permanent := he i j ne
    constructor
    · exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hb.pos.le (by nlinarith)) h.pos.le
    · rw [←mul_div_assoc,←add_div,div_le_one h.pos]
      nlinarith [mul_le_mul_of_nonneg_right (show (C i j)^2 ≤ C i j by nlinarith) hb.pos.le]
  refine ⟨h.law_sym,?_,fun e => (aux e).1,fun e => (aux e).2⟩
  intro i
  obtain ⟨j,ne,hj⟩ := hn i
  exact ⟨h.law_move ne hj,sub_lt_self _ (h.law_fixed i)⟩

end Modulus
