module
public import M.Decompose

@[expose] public section
noncomputable section
namespace Bases
open Modulus Finset Equiv Sum Real
variable {D I : Type} [Fintype D] [Nonempty D] [Fintype I] [DecidableEq I]
  {V : I → D → ℂ} {b : I → Bool} {p : ℕ}

theorem solve_lone (hp : Good p) (hV : ∀ i, normalized (V i))
    (ih : Prior D p (Fintype.card I)) (i : I) (hi : load V i ≤ 0) :
    Solved p V b := by
  let J := {j // j ∉ ({i} : Finset I)}
  let f : Unit ≃ ↥({i} : Finset I) := Fintype.equivOfCardEq (by simp)
  let e := splitAtSet {i} f
  let W := fun j : J => V j
  let a := fun j : J => b j
  have hf (u) : (f u).val = i := mem_singleton.mp (f u).property
  apply relabel_solved p V b e
  have he : V ∘ e = Sum.elim (one (V i)) W := by
    funext t
    rcases t with u|j
    · exact congrArg V (hf u)
    rfl
  have hb : b ∘ e = Sum.elim (fun _ => b i) a := by
    funext t
    rcases t with u|j
    · exact congrArg b (hf u)
    rfl
  rw [he,hb]
  have hc : Fintype.card J < Fintype.card I := by
    rw [←card_parts e,Fintype.card_unit]
    exact Nat.lt_succ_self _ |>.trans_eq (Nat.add_comm _ 1)
  refine remove_single hp (hV i) _ ?_ (ih J hc W (fun j => hV j) a)
  intro j
  have hj : j.val ∈ univ.erase i := mem_erase.mpr ⟨fun h => j.property
    (mem_singleton.mpr h),mem_univ _⟩
  have h₁ : overlap (V i) (W j)^4 ≤ 0 :=
    (single_le_sum (f:=fun k => overlap (V i) (V k)^4) (fun _ _ => by positivity) hj).trans hi
  exact le_antisymm (le_of_not_gt fun hh => (pow_pos hh 4).not_ge h₁) (nn _ _)

theorem solve_step [DecidableEq D] (hp : Good p) (hV : ∀ i, normalized (V i))
    (ih : Prior D p (Fintype.card I)) : Solved p V b := by
  cases isEmpty_or_nonempty I with
  | inl h =>
    simp [Solved,Matrix.permanent_isEmpty,score]
  | inr h =>
    by_cases hl : ∀ i, 0 < load V i
    · obtain ⟨x,hx,hb⟩ := balance (fun i j => overlap (V i) (V j)^2)
        (fun _ _ => sq_nonneg _) (load_balance hV hl)
      by_cases hscore : score p V b ≤ 2*log (gram V).permanent.re
      · exact ⟨(gaussian_floor D I V x hV hx hb).1,hscore⟩
      obtain ⟨s,hs⟩ := select_packet hp hV hl (lt_of_not_ge hscore)
      rcases (show s.card = 2 ∨ 3 ≤ s.card by have := hs.many;omega) with h2|h3
      · exact solve_two hp hV hs ih h2
      exact solve_many hp hV hs ih h3
    push Not at hl
    obtain ⟨i,h⟩ := hl
    exact solve_lone hp hV ih i h

theorem solve_prior [DecidableEq D] (hp : Good p) (n : ℕ) : Prior D p n := by
  induction n with
  | zero =>
    intro I _ _ h
    omega
  | succ n ih =>
    intro I _ _ hn V hV b
    apply solve_step hp hV
    intro T _ _ ht
    exact ih T (by omega)

theorem solve_all [DecidableEq D] (hp : Good p) (hV : ∀ i, normalized (V i)) (b : I → Bool) :
    Solved p V b :=
  solve_prior hp (Fintype.card I+1) I (Nat.lt_succ_self _) V hV b

theorem row_power [DecidableEq D] (hp : Good p) (hV : ∀ i, normalized (V i)) :
    0 < (gram V).permanent.re ∧
      ∏ i, ∑ j, ‖gram V i j‖ ^ p ≤ (gram V).permanent.re ^ 2 := by
  have h := solve_all hp hV (fun _ => false)
  have e (i : I) : (∑ j, ‖gram V i j‖^p) = 1 + mass p V (fun _ => false) i := by
    rw [←add_sum_erase _ _ (mem_univ i),show gram V i i = 1 from hV i,norm_one,one_pow]
    rfl
  have hr (i : I) : 0 < ∑ j, ‖gram V i j‖^p := by
    rw [e]
    have := mass_nn p V (fun _ => false) i
    positivity
  refine ⟨h.1,(log_le_log_iff (prod_pos fun i _ => hr i) (pow_pos h.1 2)).mp ?_⟩
  rw [log_prod (fun i _ => (hr i).ne'),log_pow]
  have he := h.2
  simp only [score,price,show multi false = 1 from rfl,one_mul] at he
  simpa only [e,Nat.cast_ofNat] using he

end Bases
