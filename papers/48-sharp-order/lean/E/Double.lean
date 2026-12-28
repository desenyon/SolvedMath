module
public import E.Dual

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv
open scoped Classical
variable {F : Type} [Field F] {m n : ℕ}

def attachTwo (A : Arr F n m) (x y : V F m) := prepend x (prepend y A)

theorem two_bad {A : Arr F n (m+1)} {x y : V F (m+1)} (g : Bad (attachTwo A x y)) :
    Bad A ∧ mix (prof A) x = 0 ∧ mix (prof A) y = 0 := by
  have h := prepend_bad (prepend_bad g).1
  have b : Bad (prepend x A) := by
    intro f hf
    let t : Fin (n+1) → Fin (n+2) := add 0 (fun k => k.succ.succ)
    have ht : Function.Injective t := add_inj ((Fin.succ_injective _).comp (Fin.succ_injective _))
      (fun k => (Fin.succ_ne_zero k.succ).symm)
    have e (j) (i) : attachTwo A x y j (t i) = prepend x A j i := by
      cases i using Fin.cases <;> simp [attachTwo,t,prepend]
    simpa only [minor,Function.comp_apply,e] using g (t ∘ f) (ht.comp hf)
  exact ⟨h.1,(prepend_bad b).2,h.2⟩

def smallMat (A : Arr F n (m+2)) (r : Fin m → Fin n) : Arr F (m+2) m :=
  fun i j => A j (r i)

theorem two_form {A : Arr F n (m+2)} {x y : V F (m+2)} {r : Fin m → Fin n}
    (hr : Function.Injective r) (b : Bad (attachTwo A x y)) :
    bil (smallMat A r) x y = 0 := by
  let s : Fin (m+1) → Fin (n+1) := add 0 (fun i => (r i).succ)
  have hs : Function.Injective s := add_inj ((Fin.succ_injective _).comp hr)
    (fun i => (Fin.succ_ne_zero _).symm)
  let t : Fin (m+2) → Fin (n+2) := add 0 (fun i => (s i).succ)
  have ht : Function.Injective t := add_inj ((Fin.succ_injective _).comp hs)
    (fun i => (Fin.succ_ne_zero _).symm)
  have z := b t ht
  rw [minor,← pm_tr] at z
  have e : tr (fun j i => attachTwo A x y j (t i)) = add x (add y (smallMat A r)) := by
    funext i j
    cases i using Fin.cases with
    | zero => simp [t,tr,attachTwo,prepend]
    | succ i =>
      simp only [tr,t,add_succ,attachTwo,prepend]
      cases i using Fin.cases <;> simp [s,smallMat]
  rw [e] at z
  exact z

theorem one_pivot (C : Arr F (m+2) m) :
    bil C (unitV F 0) (unitV F (Fin.succ 0)) = pm (fun i j => C i j.succ.succ) := by
  unfold bil
  rw [laplace,sum_eq_single_of_mem 0 (mem_univ _) (by intro i _ g;simp [unitV,g])]
  simp only [add_zero,unitV,Pi.single_eq_same,one_mul,add_succ]
  rw [laplace,sum_eq_single_of_mem 0 (mem_univ _) (by intro i _ g;rw [add_zero,cut,skipAt_zero,Pi.single_eq_of_ne ((Fin.succ_injective _).ne g),zero_mul])]
  simp only [add_zero,cut,skipAt_zero,Pi.single_eq_same,one_mul,add_succ]
  exact congrArg pm (by funext i j; simp [cut])

def multiple (A : Arr F n (m+1)) :=
  ∃ i j, i ≠ j ∧ prof A i ≠ 0 ∧ prof A j ≠ 0

variable [Fintype F]
def costTwo (A : Arr F n m) :=
  av (fun x => av (fun y => ind (Bad (attachTwo A x y))))

theorem two_front (odd : (2:F) ≠ 0) (A : Arr F n (m+2))
    (hi : prof A 0 ≠ 0) (hj : prof A (Fin.succ 0) ≠ 0) :
    costTwo A ≤ (2/size F)*(1/size F)*(1/size F) := by
  have b : ¬Bad (cut 0 (cut 0 A)) := by
    intro h
    apply hi
    rw [prof_eq]
    simpa [head_cut] using h.cons (cut 0 A 0)
  unfold Bad at b
  push Not at b
  obtain ⟨r,hr,g⟩ := b
  have w : bil (smallMat A r) (unitV F 0) (unitV F (Fin.succ 0)) ≠ 0 := by
    rw [one_pivot,← pm_tr]
    simp only [minor,cut,skipAt_zero] at g; exact g
  apply le_trans _ (mixed_two odd _ _ _ hi hj (bilPolar _) (bilHollow _) w)
  exact av_le fun x => av_le fun y => ind_mono fun h =>
    ⟨(two_bad h).2.1,(two_bad h).2.2,two_form hr h⟩

theorem two_multi (odd : (2:F) ≠ 0) (A : Arr F n (m+2)) (h : multiple A) :
    costTwo A ≤ (2/size F)*(1/size F)*(1/size F) := by
  obtain ⟨i,j,ne,a,b⟩ := h
  obtain ⟨s,h0,h1⟩ := ex_perm_pair i j ne
  have u := two_front odd (fun k => A (s k)) (by rwa [prof_perm,h0]) (by rwa [prof_perm,h1])
  apply le_trans _ u
  unfold costTwo
  rw [av_perm s.symm]
  apply av_le
  intro x
  rw [av_perm s.symm]
  apply av_le
  intro y
  apply ind_mono
  intro z
  have b := z.cols s
  simp only [attachTwo,prepend,symm_apply_apply] at b
  exact b
