module
public import E.Empty

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {m n d : ℕ}

def agree (A : Arr F n (m+1)) (G : ((Fin m ↪ Fin n) → F) → Prop) (i j : Fin (m+1)) :=
  ind (Bad A ∧ prof A i = prof A j ∧ G (prof A i))

omit [Fintype F] in
theorem front (A : Arr F n m) (x y : V F n) (G : ((Fin (m+1) ↪ Fin n) → F) → Prop)
    (h : Bad (add x (add y A)) ∧
      prof (add x (add y A)) 0 = prof (add x (add y A)) (Fin.succ 0) ∧
      G (prof (add x (add y A)) 0)) :
    Bad (add (x-y) A) ∧ Bad (add y (add y A)) ∧ (Bad A → G 0) := by
  obtain ⟨b,e,g⟩ := h
  have a : Bad (add (x-y) A) := by
    intro r hr
    have u := congrFun e ⟨r,hr⟩
    rw [prof,prof,cut_zero,cut_one] at u
    rw [minor_sub]
    exact sub_eq_zero.mpr u.symm
  refine ⟨a,?_,fun h => ?_⟩
  · intro r hr
    have t := a.cons y r hr
    rw [minor_flip,minor_sub,b r hr,zero_sub,neg_eq_zero] at t
    exact t
  have p : prof (add x (add y A)) 0 = 0 := (prof_eq _ _).mpr (by rw [cut_zero]; exact h.cons y)
  rwa [p] at g

theorem fixed_pair (odd : (2:F) ≠ 0) (e : m+d=n) (G : ((Fin (m+1) ↪ Fin n) → F) → Prop)
    (A : Arr F n m) :
    av (fun x => av (fun y => agree (add x (add y A)) G 0 (Fin.succ 0))) ≤
    ind (G 0)*ind (Bad A) + cap (size F) d * av (fun z => ind (Bad (add z A))) := by
  have q := size_pos F
  have c := cap_nonneg (q:=size F) (by linarith [size_ge F]) d
  by_cases b : Bad A
  · rw [yes b,mul_one]
    apply le_trans _ (le_add_of_nonneg_right (mul_nonneg c (av_nonneg fun _ => ind_nonneg _)))
    exact av_bound fun _ => av_bound fun _ => ind_mono fun h => (front _ _ _ _ h).2.2 b
  rw [no b,mul_zero,zero_add,av_swap]
  apply le_trans _ (mul_le_mul_of_nonneg_right (repeat_bound odd e b)
    (av_nonneg fun _ => ind_nonneg _))
  rw [← av_rmul]
  apply av_le
  intro y
  rw [av_via (Equiv.subRight y) (fun z => ind (Bad (add z A))),← av_mul]
  apply av_le
  intro x
  rw [← ind_and]
  exact ind_mono fun h => ⟨(front _ _ _ _ h).2.1,(front _ _ _ _ h).1⟩

theorem distinct_pair (odd : (2:F) ≠ 0) (e : m+d=n) (G : ((Fin (m+1) ↪ Fin n) → F) → Prop)
    (i j : Fin (m+2)) (ij : i ≠ j) :
    av (fun A : Arr F n (m+2) => agree A G i j) ≤
    ind (G 0)*beta F n m + cap (size F) d * beta F n (m+1) := by
  let a : Bool → Fin (m+2) := fun b => if b then Fin.succ 0 else 0
  let b : Bool → Fin (m+2) := fun t => if t then j else i
  have ha : Function.Injective a := by intro x y; cases x <;> cases y <;> simp [a]
  have hb : Function.Injective b := by intro x y; cases x <;> cases y <;> simp [b,ij,ij.symm]
  obtain ⟨s,hs⟩ := Perm.exists_extending_pair a b ha hb
  have s0 : s 0 = i := hs false
  have s1 : s (Fin.succ 0) = j := hs true
  have g (A : Arr F n (m+2)) : agree (fun t => A (s t)) G 0 (Fin.succ 0) = agree A G i j := by
    have h : Bad (fun t => A (s t)) ↔ Bad A :=
      ⟨fun r => by simpa using r.cols s.symm,fun r => r.cols s⟩
    rw [agree,agree,prof_perm,prof_perm,s0,s1,h]
  rw [← av_eq g,← av_perm s (fun A => agree A G 0 (Fin.succ 0)),av_cons]
  simp only [av_cons (n:=m)]
  have h (x : V F n) :
      av (fun y => av (fun A : Arr F n m => agree (add x (add y A)) G 0 (Fin.succ 0))) =
      av (fun A : Arr F n m => av (fun y => agree (add x (add y A)) G 0 (Fin.succ 0))) := av_swap _
  simp only [h]
  rw [av_swap]
  apply le_trans (av_le (fixed_pair odd e G))
  rw [av_add,av_mul,av_mul,av_swap (fun A z => ind (Bad (add z A)))]
  unfold beta
  rw [av_cons (n:=m)]
