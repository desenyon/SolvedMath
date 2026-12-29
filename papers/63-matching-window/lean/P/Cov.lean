module
public import P.Holes

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv
open scoped Classical
variable {F : Type} [Fintype F] {m n : ℕ}

def partialLive (S : Finset (Fin m)) (A : Arr (Cell F) n m) :=
  ∀ j ∈ S, ¬empty (A j)
def test (S : Finset (Fin m)) (A : Arr (Cell F) n m) :=
  ind (partialLive S A)*ind (full A)

omit [Fintype F] in
theorem keep (S : Finset (Fin m)) (i : Fin m) (t : i ∉ S)
    (A : Arr (Cell F) n m) (y : V (Cell F) n) :
    partialLive S (renew i A y) ↔ partialLive S A := by
  unfold partialLive
  apply forall_congr'
  intro j
  by_cases a : j ∈ S
  · rw [renew,update_of_ne (show j ≠ i by rintro rfl;contradiction)]
  simp [a]

def bonus (S : Finset (Fin m)) (i : Fin m) (A : Arr (Cell F) n m) (y : V (Cell F) n) :=
  ind (partialLive S A)*(ind (full (renew i A y))-ind (fixed i A))

omit [Fintype F] in
theorem bonus_eq (S : Finset (Fin m)) (i : Fin m) (t : i ∉ S)
    (A : Arr (Cell F) n m) (y : V (Cell F) n) :
    test S (renew i A y) = bonus S i A y + ind (partialLive S A)*ind (fixed i A) ∧
    test (insert i S) (renew i A y) =
      bonus S i A y + (1-ind (empty y))*(ind (partialLive S A)*ind (fixed i A)) := by
  have a : partialLive (insert i S) (renew i A y) ↔ ¬empty y ∧ partialLive S A := by
    rw [← keep S i t A y]
    simp [partialLive,renew]
  unfold test bonus
  rw [a,keep S i t]
  constructor
  · ring
  by_cases g : empty y
  · rw [fixed_empty i A g,yes g]
    simp [g]
  rw [no g,show (¬empty y ∧ partialLive S A) ↔ partialLive S A by simp [g]]
  ring

theorem bonus_bounds (S : Finset (Fin m)) (i : Fin m)
    (A : Arr (Cell F) n m) (d : Fin n → Dist (Cell F)) :
    0 ≤ avg (joint d) (bonus S i A) ∧ avg (joint d) (bonus S i A) ≤ avg (joint d) (rescue i A) := by
  exact ⟨avg_nonneg _ (fun y => mul_nonneg (ind_nonneg _) (rescue_bounds i A y).1),
    avg_le _ (fun y => (mul_le_of_le_one_left (rescue_bounds i A y).1
      (ind_le_one (partialLive S A))).trans (rescue_bounds i A y).2)⟩

def price (d : Fin n → Dist (Cell F)) (m : ℕ) :=
  pr (joint d) empty *
    ∑ j, (pr (d j) (fun x => x.2=false))^(m-1)*(1-pr (d j) (fun x => x.2=false))

theorem cov_one (S : Finset (Fin m)) (i : Fin m) (t : i ∉ S)
    (d : Fin n → Dist (Cell F)) :
    |avg (table d m) (test (insert i S)) -
      (1-pr (joint d) empty)*avg (table d m) (test S)| ≤ price d m := by
  let G := fun A => avg (joint d) (bonus S i A)
  let H := fun A : Arr (Cell F) n m => ind (partialLive S A) * ind (fixed i A)
  let r := pr (joint d) empty
  have a : avg (table d m) (test S) = avg (table d m) G + avg (table d m) H := by
    rw [table,entries,refresh _ i]
    simp only [(fun A y => (bonus_eq S i t A y).1),avg_add,avg_const]
    rfl
  have b : avg (table d m) (test (insert i S)) =
      avg (table d m) G + (1-r)*avg (table d m) H := by
    rw [table,entries,refresh _ i]
    simp only [(fun A y => (bonus_eq S i t A y).2),avg_add,avg_rmul,avg_sub,avg_const,avg_mul]
    rfl
  have q := pr_nonneg (joint d) empty
  have v : 0 ≤ avg (table d m) G := avg_nonneg _ fun A => (bonus_bounds S i A d).1
  rw [a,b,show pr (joint d) empty = r from rfl,
    show avg (table d m) G + (1-r)*avg (table d m) H -
      (1-r)*(avg (table d m) G+avg (table d m) H) = r*avg (table d m) G by ring,
    abs_of_nonneg (mul_nonneg q v),price,← rescue_mean d i]
  exact mul_le_mul_of_nonneg_left (avg_le _ fun A => (bonus_bounds S i A d).2) q

theorem cov_many (S : Finset (Fin m)) (d : Fin n → Dist (Cell F)) :
    |avg (table d m) (test S) -
      (1-pr (joint d) empty)^S.card * pr (table d m) full| ≤ S.card * price d m := by
  induction S using Finset.induction_on with
  | empty =>
    have e : test ∅ = fun A : Arr (Cell F) n m => ind (full A) := by
      funext A
      simp [test,partialLive]
    simp [e,pr]
  | @insert i S h ih =>
    let r := 1-pr (joint d) empty
    have l : 0 ≤ r := sub_nonneg.mpr (pr_le _ _)
    have u : r ≤ 1 := sub_le_self _ (pr_nonneg _ _)
    rw [card_insert_of_notMem h,pow_succ',mul_assoc,Nat.cast_succ,add_mul,one_mul,add_comm (_*price d m)]
    refine (abs_sub_le _ (r*avg (table d m) (test S)) _).trans
      (add_le_add (cov_one S i h d) ?_)
    rw [← mul_sub,abs_mul,abs_of_nonneg l]
    exact (mul_le_of_le_one_left (abs_nonneg _) u).trans ih
