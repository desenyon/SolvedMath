module
public import E.Typical

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv
open scoped Classical
variable {F : Type} [Field F] {m n : ℕ}

theorem bil_bad [Fintype F] (A : Arr F (n+2) n) :
    (∀ x y, bil A x y = 0) ↔ Bad A := by
  constructor
  · intro h
    have u (y : V F (n+2)) := (fill (add y A)).mp (fun x => h x y)
    by_contra b
    have a := extend_bound (d:=2) rfl b
    have v : av (fun x => ind (Bad (add x A))) = 1 := by simp only [yes (u _),av_const]
    rw [v,le_div_iff₀ (pow_pos (size_pos F) _)] at a
    nlinarith [size_ge F]
  exact fun b x y => (square_bad _).mp ((b.cons y).cons x)

theorem bil_ker (A : Arr F (n+2) n) (x : V F (n+2)) :
    NullAt (bil A) x ↔ Bad (add x A) := fill _

theorem bil_lead (A : Arr F (n+1) n) (v w : V F (n+1)) (x : V F n) (a b : F) :
    bil (prepend x A) (add a v) (add b w) =
      pm (add (add a (add b x)) (tr (add v (add w A)))) := by
  unfold bil
  rw [← pm_tr]
  congr 1
  funext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [tr]
  all_goals cases ‹Fin (n+1)› using Fin.cases <;> simp [prepend]

theorem slices_eval (A : Arr F (n+3) n) (i : Fin (n+3)) (v w : V F (n+3)) :
    slices A (unitV F i) v w = bil (fun j => cut i (A j)) (cut i v) (cut i w) := by
  rw [(isCubic A).swap]
  change pm (add (unitV F i) (add w (add v A))) = _
  rw [laplace,sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => by simp [unitV,hj])]
  rw [bil_flip]
  simp only [add_zero,unitV,Pi.single_eq_same,one_mul,add_succ,bil]
  congr 1
  funext j
  cases j using Fin.cases with
  | zero => simp
  | succ j => simp only [add_succ]; cases j using Fin.cases <;> simp

theorem slices_join [Fintype F] (A : Arr F (n+1) n) (x y : V F n)
    (e : slices (prepend x (prepend y A)) (unitV F 0) =
      slices (prepend x (prepend y A)) (unitV F (Fin.succ 0))) :
    Bad (prepend (y-x) A) := by
  apply (bil_bad _).mp
  intro v w
  have g := congrFun (congrFun e (add 0 v)) (add 0 w)
  have a : v = add (v 0) (cut 0 v) := by funext i;cases i using Fin.cases <;> simp [cut]
  have b : w = add (w 0) (cut 0 w) := by funext i;cases i using Fin.cases <;> simp [cut]
  rw [slices_eval,slices_eval] at g
  have l : cut (Fin.succ 0) (add 0 v) = add 0 (cut 0 v) := by
    conv => lhs; rw [a]
    rw [cut_one]
  have r : cut (Fin.succ 0) (add 0 w) = add 0 (cut 0 w) := by
    conv => lhs; rw [b]
    rw [cut_one]
  rw [l,r,cut_zero,cut_zero] at g
  simp only [prepend,cut_zero,cut_one] at g
  change bil (prepend y A) v w = bil (prepend x A) _ _ at g
  rw [a,b] at g ⊢
  simp only [cut_zero,bil_lead] at g ⊢
  rw [show add (v 0) (add (w 0) (y-x)) =
    add (v 0) (add (w 0) y) - add 0 (add 0 x) by
      funext i
      cases i using Fin.cases with
      | zero => simp
      | succ i => simp only [Pi.sub_apply,add_succ]; cases i using Fin.cases <;> simp]
  rw [show ∀ (p q : V F (n+2)) (B : Arr F (n+2) (n+1)),
    pm (add (p-q) B) = pm (add p B) - pm (add q B) from fun p q B => minor_sub B p q id]
  exact sub_eq_zero.mpr g

theorem ex_perm_pair (i j : Fin (m+2)) (ij : i ≠ j) :
    ∃ s : Perm (Fin (m+2)), s 0 = i ∧ s (Fin.succ 0) = j := by
  let a : Bool → Fin (m+2) := fun b => if b then Fin.succ 0 else 0
  let b : Bool → Fin (m+2) := fun t => if t then j else i
  have ha : Function.Injective a := by intro x y; cases x <;> cases y <;> simp [a]
  have hb : Function.Injective b := by intro x y; cases x <;> cases y <;> simp [b,ij,ij.symm]
  obtain ⟨s,hs⟩ := Perm.exists_extending_pair a b ha hb
  exact ⟨s,hs false,hs true⟩

theorem perm_slices (A : Arr F (n+3) n) (s : Perm (Fin (n+3))) (i : Fin (n+3))
    (v w : V F (n+3)) :
    slices (fun j k => A j (s k)) (unitV F i) v w =
    slices A (unitV F (s i)) (fun k => v (s.symm k)) (fun k => w (s.symm k)) := by
  unfold slices bil
  rw [← pm_rows (add (fun k => v (s.symm k)) _) s]
  congr 1
  funext j k
  cases j using Fin.cases with
  | zero => simp
  | succ j =>
    simp only [add_succ]
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      simp only [add_succ]
      cases j using Fin.cases <;> simp [unitV,Pi.single_apply]

variable [Fintype F]
def sameSlice (A : Arr F (n+3) n) (i j : Fin (n+3)) :=
  slices A (unitV F i) = slices A (unitV F j)

theorem join_bound (i j : Fin (n+3)) (ij : i ≠ j) :
    av (fun A : Arr F (n+3) n => ind (sameSlice A i j)) ≤ beta F (n+2) n := by
  obtain ⟨s,hs,ht⟩ := ex_perm_pair i j ij
  let e : Perm (Arr F (n+3) n) :=
    Equiv.piCongrRight (fun _ => s.symm.arrowCongr (Equiv.refl F))
  have g (A : Arr F (n+3) n) : sameSlice A i j → sameSlice (e A) 0 (Fin.succ 0) := by
    intro h
    unfold sameSlice at *
    change slices (fun t k => A t (s k)) _ = slices (fun t k => A t (s k)) _
    funext v w
    rw [perm_slices,perm_slices,hs,ht,h]
  apply (av_le fun A => ind_mono (g A)).trans
  rw [← av_via e (fun A => ind (sameSlice A 0 (Fin.succ 0))),av_prepend,beta,av_prepend]
  conv => rhs; rw [av_prepend]
  apply av_le
  intro A
  rw [av_swap]
  apply av_bound
  intro x
  rw [av_via (Equiv.subRight x) (fun y => ind (Bad (prepend y A)))]
  exact av_le fun y => ind_mono (slices_join A x y)

theorem few_narrow {δ : ℝ} (s : 0<δ) (big : 2 * size F ^ 3 ≤ δ^2 * size (Fin (n+3))) :
    av (fun A : Arr F (n+3) n => ind (¬Spread (slices A) δ)) ≤
      (2 * size F ^ 3 / δ^2) * beta F (n+2) n := by
  let D (A : Arr F (n+3) n) (i j : Fin (n+3)) := ind (sameSlice A i j) - ind (j=i)
  have a (A : Arr F (n+3) n) :
      ind (¬Spread (slices A) δ) ≤
      (2*size F^3 / δ^2) * av (fun i => av (D A i)) := by
    by_cases k : Spread (slices A) δ
    · rw [no (not_not.mpr k)]
      apply mul_nonneg (by have := size_pos F; positivity)
      apply av_nonneg
      intro i
      exact av_nonneg fun j => sub_nonneg.mpr (ind_mono fun g => by rw [g];rfl)
    rw [yes k]
    have m : av (fun i => av (D A i)) = sliceHits (slices A) - 1/size (Fin (n+3)) := by
      simp only [D,av_sub,av_one,av_const,sliceHits,sameSlice]
    rw [m,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos s)]
    have l := not_lt.mp k
    change δ^2 ≤ size F^3 * sliceHits (slices A) at l
    have u : 2 * size F ^ 3 * (1/size (Fin (n+3))) ≤ δ^2 := by
      rw [← mul_div_assoc,mul_one,div_le_iff₀ (size_pos _)]
      exact big
    linarith
  apply (av_le a).trans
  rw [av_mul,av_swap]
  apply mul_le_mul_of_nonneg_left _ (by have := size_pos F; positivity)
  apply av_bound
  intro i
  rw [av_swap]
  apply av_bound
  intro j
  by_cases b : j=i
  · subst j
    simpa only [D,sameSlice,yes rfl,sub_self,av_const] using beta_nonneg F (n+2) n
  simpa only [D,no b,sub_zero] using join_bound (F:=F) i j (Ne.symm b)
