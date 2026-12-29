module
public import E.Features

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Equiv
open scoped Classical
variable {n m : ℕ} {F : Type} [Field F]

theorem pair_perm {i j : Fin (n+2)} (h : i ≠ j) :
    ∃ e : Perm (Fin (n+2)), e 0 = j ∧ e (Fin.succ 0) = i := by
  let f (a b : Fin (n+2)) : Fin 2 → Fin (n+2) := add a (fun _ => b)
  have inj {a b} (w : a ≠ b) : Injective (f a b) := add_inj
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => w)
  obtain ⟨e,t⟩ := Perm.exists_extending_pair _ _ (inj (Fin.succ_ne_zero (0 : Fin (n+1))).symm)
    (inj h.symm)
  exact ⟨e,t 0,by simpa only [f,add_succ] using t (Fin.succ 0)⟩

theorem minor_tr_add (A : Arr F n (m+1)) (r : Fin m → Fin n) (i : Fin n) :
    minor A (add i r) = pm (add (tr A i) (fun l => tr A (r l))) := by
  rw [minor,← pm_tr]
  congr 1
  funext j k
  cases j using Fin.cases <;> simp [tr]

theorem pm_sub (A : Arr F (m+1) m) (x y : V F (m+1)) :
    pm (add (x-y) A) = pm (add x A) - pm (add y A) :=
  minor_sub A x y id

theorem reduce_row (r : Fin m → Fin (n+1)) (h : ∀ j, r j ≠ 0) :
    ∃ t : Fin m → Fin n, r = fun j => (t j).succ :=
  ⟨fun j => (r j).pred (h j),funext fun _ => (Fin.succ_pred _ _).symm⟩

def InAll (W : AddSubgroup F) (A : Arr F n m) :=
  ∀ r : Fin m → Fin n, Injective r → minor A r ∈ W

variable (A : Arr F (n+2) m) (e : Perm (Fin (n+2)))

theorem merge_away (t : Fin m → Fin n) :
    minor (merge e A) (fun j => (t j).succ) =
      minor A (fun j => e (t j).succ.succ) := by
  simp only [minor,merge,tr,add_succ]

theorem merge_here (A : Arr F (n+2) (m+1)) (t : Fin m → Fin n) :
    minor (merge e A) (add 0 (fun j => (t j).succ)) =
      minor A (add (e 0) (fun j => e (t j).succ.succ)) -
        minor A (add (e (Fin.succ 0)) (fun j => e (t j).succ.succ)) := by
  rw [minor_tr_add,minor_tr_add,minor_tr_add,← pm_sub]
  have e₂ (B : Arr F (m+1) (n+1)) : tr (tr B) = B := rfl
  simp only [merge,e₂,add_zero,add_succ]

def Agree (W : AddSubgroup F) (i j : Fin (n+2)) :=
  ∀ r, feat A i r - feat A j r ∈ W

variable {W : AddSubgroup F}

theorem merge_away_mem (h : Agree A W (e (Fin.succ 0)) (e 0)) (t : Fin m → Fin n)
    (ht : Injective t) : minor (merge e A) (fun j => (t j).succ) ∈ W := by
  let r := fun j => e (t j).succ.succ
  have hr : Injective r := e.injective.comp ((Fin.succ_injective _).comp
    ((Fin.succ_injective _).comp ht))
  have a (j) : e (Fin.succ 0) ≠ r j :=
    e.injective.ne ((Fin.succ_injective _).ne (Fin.succ_ne_zero _).symm)
  have b (j) : e 0 ≠ add (e (Fin.succ 0)) r j := by
    cases j using Fin.cases with
    | zero => exact e.injective.ne (Fin.succ_ne_zero _).symm
    | succ j => rw [add_succ]; exact e.injective.ne (Fin.succ_ne_zero _).symm
  have k := h ⟨add (e (Fin.succ 0)) r,add_inj hr a⟩
  simp only [feat,out,Embedding.coeFn_mk,basis_head A a,basis_miss A b,sub_zero] at k
  rw [merge_away]
  exact k

theorem merge_here_mem (A : Arr F (n+2) (m+1))
    (h : Agree A W (e (Fin.succ 0)) (e 0)) (t : Fin m → Fin n)
    (ht : Injective t) : minor (merge e A) (add 0 (fun j => (t j).succ)) ∈ W := by
  let r := fun j => e (t j).succ.succ
  have hr : Injective r := e.injective.comp ((Fin.succ_injective _).comp
    ((Fin.succ_injective _).comp ht))
  have a (j) : e 0 ≠ r j := e.injective.ne (Fin.succ_ne_zero _).symm
  have b (j) : e (Fin.succ 0) ≠ add (e 0) r j := by
    cases j using Fin.cases with
    | zero => exact e.injective.ne (Fin.succ_ne_zero _)
    | succ j =>
      rw [add_succ]
      exact e.injective.ne ((Fin.succ_injective _).ne (Fin.succ_ne_zero _).symm)
  let s := add (e (Fin.succ 0)) (add (e 0) r)
  have hs : Injective s := add_inj (add_inj hr a) b
  have k := h ⟨s,hs⟩
  have z := basis_hit A hs (Fin.succ 0)
  simp only [s,add_succ,add_zero,cut_one] at z
  simp only [feat,out,Embedding.coeFn_mk,s,basis_head A b,z] at k
  rw [merge_here]
  exact k

theorem merge_mem (h : Agree A W (e (Fin.succ 0)) (e 0)) : InAll W (merge e A) := by
  intro r hr
  by_cases u : ∃ j, r j = 0
  · obtain ⟨j,hj⟩ := u
    cases m with
    | zero => exact Fin.elim0 j
    | succ m =>
      have a (l) : cut j r l ≠ 0 := hj ▸ hr.ne (skipAt_ne j l)
      obtain ⟨t,ht⟩ := reduce_row _ a
      have b := cut_inj hr j
      rw [ht] at b
      rw [← minor_rows _ _ (swap 0 j),← head_cut,hj,ht]
      exact merge_here_mem e A h t (fun _ _ g => b (congrArg Fin.succ g))
  push Not at u
  obtain ⟨t,rfl⟩ := reduce_row _ u
  exact merge_away_mem A e h t (fun _ _ g => hr (congrArg Fin.succ g))
