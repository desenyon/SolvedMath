module
public import E.Fibers
public import E.Collision

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv
open scoped Classical
variable {F : Type} [Field F] {m n : ℕ}

theorem skip_surj {i j : Fin (m+1)} (h : j ≠ i) : ∃ l, skipAt i l = j := by
  have g : swap 0 i j ≠ 0 := by
    intro a
    exact h (by simpa using congrArg (swap 0 i) a)
  obtain ⟨l,e⟩ := Fin.exists_succ_eq_of_ne_zero g
  exact ⟨l,by rw [skipAt,e,swap_apply_self]⟩

theorem cut_reorder (e : Perm (Fin (m+1))) (i : Fin (m+1)) :
    ∃ t : Perm (Fin m), ∀ j, e (skipAt i j) = skipAt (e i) (t j) := by
  choose f hf using fun j => skip_surj (e.injective.ne (skipAt_ne i j))
  have g : Function.Injective f := by
    intro j k h
    apply skipAt_inj i
    apply e.injective
    rw [← hf,← hf,h]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp g),fun j => (hf j).symm⟩

def prof (A : Arr F n (m+1)) (i : Fin (m+1)) (r : Fin m ↪ Fin n) : F :=
  minor (cut i A) r

theorem prof_eq (A : Arr F n (m+1)) (i : Fin (m+1)) :
    prof A i = 0 ↔ Bad (cut i A) := by
  constructor
  · intro h r hr
    exact congrFun h ⟨r,hr⟩
  exact fun h => funext fun r => h r r.injective

theorem prof_perm (A : Arr F n (m+1)) (e : Perm (Fin (m+1))) (i : Fin (m+1)) :
    prof (fun j => A (e j)) i = prof A (e i) := by
  obtain ⟨t,ht⟩ := cut_reorder e i
  funext r
  unfold prof
  rw [← minor_cols (cut (e i) A) r t]
  congr 1
  funext j
  exact congrArg A (ht j)

theorem tail_prof (A : Arr F n (m+1)) (x : V F n) (i : Fin (m+1)) :
    prof (add x A) i.succ = 0 ↔ Bad (add x (cut i A)) := by
  let e : Perm (Fin (m+2)) := Perm.decomposeFin.symm (0,swap 0 i)
  have e0 : e 0 = 0 := by simp [e,Perm.decomposeFin_symm_apply_zero]
  have es (j) : e j.succ = (swap 0 i j).succ := by simp [e,Perm.decomposeFin_symm_apply_succ]
  have eq : (fun j => add x A (e j)) = add x (add (A i) (cut i A)) := by
    funext j
    cases j using Fin.cases <;> simp [e0,es,head_cut]
  have g := prof_perm (add x A) e (Fin.succ 0)
  rw [eq,es,swap_apply_left] at g
  rw [← g,prof_eq,cut_one]

def prepend (x : V F m) (A : Arr F n m) : Arr F (n+1) m := fun j => add (x j) (A j)

theorem prepend_bad {A : Arr F n (m+1)} {x : V F (m+1)} (h : Bad (prepend x A)) :
    Bad A ∧ mix (prof A) x = 0 := by
  constructor
  · intro r hr
    have g := h (fun i => (r i).succ) ((Fin.succ_injective _).comp hr)
    simpa [minor,prepend] using g
  funext r
  have g := h (add 0 (fun i => (r i).succ)) (add_inj ((Fin.succ_injective _).comp r.injective)
    (fun i => (Fin.succ_ne_zero (r i)).symm))
  unfold minor at g
  rw [← pm_tr,laplace] at g
  change ∑ i, x i * minor (cut i A) r = 0
  apply Eq.trans _ g
  apply sum_congr rfl
  intro i _
  rw [minor,← pm_tr]
  unfold tr cut prepend
  simp only [add_zero,add_succ]

omit [Field F] in
theorem av_prepend [Fintype F] (f : Arr F (n+1) m → ℝ) :
    av f = av (fun A : Arr F n m => av (fun x : V F m => f (prepend x A))) := by
  let e : Arr F n m × V F m ≃ Arr F (n+1) m :=
    { toFun := fun p => prepend p.2 p.1
      invFun := fun B => (fun j i => B j i.succ,fun j => B j 0)
      left_inv := by rintro ⟨A,x⟩; simp [prepend]
      right_inv := by
        intro B
        funext j i
        cases i using Fin.cases <;> simp [prepend] }
  rw [av_via e,av_prod]
  rfl

theorem next_beta (F : Type) [Field F] [Fintype F] (n m : ℕ) :
    beta F (n+1) (m+1) ≤ av (fun A : Arr F n (m+1) => ind (Bad A)*chance (prof A)) := by
  rw [beta,av_prepend]
  apply av_le
  intro A
  rw [chance,← av_mul]
  apply av_le
  intro x
  rw [← ind_and]
  exact ind_mono prepend_bad
