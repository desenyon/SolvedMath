module
public import E.Weak
public import E.Erase

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {m n : ℕ}

theorem rate_single (u : V F (n+2)) (a : u ≠ 0) :
    rate u ≤ beta F (n+1) n := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp a
  let b := u i
  have hb : b ≠ 0 := h
  let v := add b (0 : V F (n+1))
  rw [rate_perm u (swap 0 i)]
  apply le_trans (erase_many _ v ?_)
  · rw [rate,av_cons,av_swap,← score_square]
    apply av_le
    intro A
    apply av_bound
    intro x
    have e : pm (prepend v (add x A)) = b*pm A := by
      rw [← pm_tr,laplace,sum_eq_single_of_mem 0 (mem_univ _) (by
        intro j _ hj
        obtain ⟨t,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
        simp [tr,prepend,v])]
      rw [← pm_tr (fun j => cut 0 (tr (prepend v (add x A)) j.succ))]
      have q : tr (fun j => cut 0 (tr (prepend v (add x A)) j.succ)) = A := by
        funext j l
        simp [tr,cut,prepend]
      rw [q];rfl
    rw [e,score_smul _ _ hb]
  intro j
  cases j using Fin.cases <;> simp [v,b]

omit [Field F] in
theorem av_tr (g : Arr F m n → ℝ) : av (fun A : Arr F n m => g (tr A)) = av g :=
  (av_via (⟨tr,tr,fun _ => rfl,fun _ => rfl⟩ : Arr F n m ≃ Arr F m n) g).symm

theorem fixed_col (x : V F (n+2)) (hx : x ≠ 0) :
    av (fun A : Arr F (n+2) (n+1) => score (pm (add x A))) ≤ beta F (n+1) n := by
  apply le_trans _ (rate_single x hx)
  conv => rhs; rw [rate,← av_tr]
  apply av_le
  intro A
  rw [← pm_tr]
  have e : tr (add x A) = prepend x (tr A) := by
    funext i j
    cases j using Fin.cases <;> simp [tr,prepend]
  rw [e]

theorem fixed_row (x : V F (n+1)) (hx : x ≠ 0) :
    av (fun A : Arr F (n+1) (n+1) => ind (Bad (prepend x A))) ≤ beta F (n+1) n := by
  have e (A : Arr F (n+1) (n+1)) :
      ind (Bad (prepend x A)) = av (fun y => score (pm (add y (prepend x A)))) :=
    (score_column _).symm
  rw [av_eq e,av_swap,av_cons]
  apply av_bound
  intro b
  have h : add b x ≠ 0 := fun q => hx (funext fun i => by simpa using congrFun q i.succ)
  apply le_trans _ (rate_single _ h)
  conv => rhs; rw [rate,av_cons]
  apply av_le
  intro y
  apply av_le
  intro A
  have g : add (add b y) (prepend x A) = prepend (add b x) (add y A) := by
    funext i j
    cases i using Fin.cases <;> simp [prepend]
  rw [g]

theorem fixed_short (x : V F (n+2)) (hx : x ≠ 0) (l : m ≤ n) :
    av (fun A : Arr F (n+2) m => ind (Bad (add x A))) ≤ beta F (n+1) n := by
  suffices e : av (fun A : Arr F (n+2) m => ind (Bad (add x A))) ≤
      av (fun A : Arr F (n+2) n => ind (Bad (add x A))) by
    apply e.trans
    apply le_trans _ (fixed_col x hx)
    rw [av_cons (n:=n),av_swap]
    apply av_le
    intro A
    rw [← score_column]
    apply av_le
    intro y
    exact le_of_eq (congrArg score (minor_flip A y x id))
  suffices g : ∀ k, m ≤ k → av (fun A : Arr F (n+2) m => ind (Bad (add x A))) ≤
      av (fun A : Arr F (n+2) k => ind (Bad (add x A))) from g n l
  intro k hk
  induction k,hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    refine ih.trans ?_
    conv => rhs; rw [av_cons]
    rw [← av_const (X:=V F (n+2)) (av (fun A : Arr F (n+2) k => ind (Bad (add x A))))]
    apply av_le
    intro y
    apply av_le
    intro A
    apply ind_mono
    intro b r hr
    exact (minor_flip A x y r).trans (b.cons y r hr)
