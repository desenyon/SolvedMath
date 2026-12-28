module
public import E.Fixed

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv
open scoped Classical
variable {F : Type} [Field F] {n : ℕ}

def sliceB (C : Arr F (n+1) n) (t : V F n) (x y : V F (n+1)) :=
  bil (prepend t C) (add 0 x) (add 0 y)

theorem pad_sum (x y : V F n) (a : F) :
    add 0 (x+a • y) = add (0:F) x + a • add 0 y := by
  funext i
  cases i using Fin.cases <;> simp

theorem slice_polar (C : Arr F (n+1) n) (t : V F n) : Polar (sliceB C t) := by
  refine ⟨fun x y => bil_flip _ _ _,fun x y z a => ?_⟩
  unfold sliceB
  rw [pad_sum,(bilPolar _).lin]

theorem slice_pm (C : Arr F (n+1) n) (t : V F n) (x y : V F (n+1)) :
    sliceB C t x y = pm (prepend (add 0 (add 0 t)) (add x (add y C))) := by
  have h : add (add 0 x) (add (add 0 y) (prepend t C)) =
      prepend (add 0 (add 0 t)) (add x (add y C)) := by
    funext i
    cases i using Fin.cases with
    | zero => simp [prepend]
    | succ i =>
      simp only [add_succ,prepend]
      cases i using Fin.cases <;> simp [prepend]
  exact congrArg pm h

theorem slice_trans (C : Arr F (n+1) n) (t : V F n) (x y : V F (n+1)) :
    sliceB C t x y = pm (add (add 0 (add 0 t)) (prepend x (prepend y (tr C)))) := by
  rw [slice_pm,← pm_tr]
  congr 1
  funext i j
  cases i using Fin.cases with
  | zero => simp [prepend,tr]
  | succ i =>
    simp only [tr,prepend,add_succ]
    cases j using Fin.cases with
    | zero => simp
    | succ j => simp only [add_succ]; cases j using Fin.cases <;> simp [tr]

variable [Fintype F]
theorem quad_linear (odd : (2:F) ≠ 0) {B : Form F n} (h : Polar B)
    {c : F} (hc : c ≠ 0) (w : V F n) :
    (av (fun x => score (B (w+c • x) x)))^2 ≤ av (fun x => av (fun y => score (B x y))) := by
  let D : Form F n := fun x y => c*B x y
  have l : Polar D := by
    refine ⟨fun x y => congrArg (c*·) (h.sym x y),fun x y z a => ?_⟩
    unfold D
    rw [h.lin];ring
  apply (quadratic_bias odd l (fun x => B (w+c • x) x) ?_).trans
  · apply av_le
    intro x
    have a := score_linear (B x) (h.lin x) 0
    have e : (∀ y, B x y = 0) ↔ NullAt D x := by
      exact forall_congr' fun y => by rw [show D y x = c*B x y from congrArg (c*·) (h.sym _ _)]
                                          ;simp [hc]
    simp only [zero_add,e,score_zero,mul_one] at a
    exact a.symm.le
  intro x y
  unfold D
  rw [h.left,h.left x,h.left y,h.plus,h.plus,h.sym (x+y) x,h.sym (x+y) y,
      h.plus,h.plus,h.sym x y]
  ring

theorem padded_bound (W : Arr F (n+2) (n+1)) :
    ind (Bad W) ≤ av (fun t : V F n => score (pm (add (add 0 (add 0 t)) W))) := by
  let L := fun t : V F n => pm (add (add 0 (add 0 t)) W)
  have l (x y : V F n) (a : F) : L (x+a • y) = L x + a*L y := by
    simp only [L,pad_sum,linear_pm]
  have e := score_linear L l 0
  simp only [zero_add,score_zero,mul_one] at e
  apply le_trans _ e.symm.le
  exact ind_mono fun b t => (fill _).mpr b _

def squareCost (F : Type) [Field F] [Fintype F] (n : ℕ) :=
  1 / size F^n + beta F (n+1) n

theorem two_rows_sq (odd : (2:F) ≠ 0) {c : F} (hc : c ≠ 0)
    (w : Arr F (n+1) n → V F (n+1)) :
    (av (fun C => av (fun x => ind (Bad (prepend (w C + c • x) (prepend x (tr C)))))))^2 ≤
      squareCost F n := by
  have e (C : Arr F (n+1) n) (x : V F (n+1)) :
      ind (Bad (prepend (w C + c • x) (prepend x (tr C)))) ≤
      av (fun t => score (sliceB C t (w C+c • x) x)) := by
    simp only [slice_trans]
    exact padded_bound _
  apply le_trans (pow_le_pow_left₀ (av_nonneg fun _ => av_nonneg fun _ => ind_nonneg _)
    (av_le fun C => av_le (e C)) 2)
  have r (C : Arr F (n+1) n) :
      (av (fun x => av (fun t => score (sliceB C t (w C+c • x) x))))^2 ≤
      av (fun t => av (fun x => av (fun y => score (sliceB C t x y)))) := by
    rw [av_swap]
    apply (av_sq_le _).trans
    apply av_le
    intro t
    rw [← sq]
    exact quad_linear odd (slice_polar C t) hc (w C)
  apply (av_sq_le _).trans
  have u := av_le r
  simp only [sq] at u
  apply u.trans
  rw [av_swap,squareCost,show 1/size F^n = av (fun x : V F n => ind (x=0)) by
    rw [av_one];simp [size,V]]
  conv => rhs; rhs; rw [← av_const (X:=V F n) (beta _ _ _)]
  rw [← av_add]
  apply av_le
  intro t
  have g : av (fun C : Arr F (n+1) n => av (fun x => av (fun y => score (sliceB C t x y)))) =
      rate (add 0 (add 0 t)) := by
    conv => rhs; rw [rate,av_cons,av_swap]
    simp only [av_cons (X:=V F (n+1)) (n:=n)]
    conv => rhs; rw [av_swap]
    apply av_eq
    intro C
    rw [av_swap]
    simp only [slice_pm]
  rw [g]
  by_cases h : t=0
  · rw [yes h]
    exact le_trans (av_bound fun _ => score_le _) (le_add_of_nonneg_right (beta_nonneg _ _ _))
  rw [no h,zero_add]
  apply rate_single
  intro z
  exact h (funext fun j => by simpa only [add_succ,Pi.zero_apply] using congrFun z j.succ.succ)
