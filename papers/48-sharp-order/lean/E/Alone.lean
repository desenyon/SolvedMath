module
public import E.Double

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv
open scoped Classical
variable {F : Type} [Field F] {m n d : ℕ}

def trim (A : Arr F (n+1) m) (r : Fin (n+1)) : Arr F n m :=
  fun i => cut r (A i)

theorem vanish_cut {A : Arr F (n+1) (m+1)} {j : Fin (m+1)} (z : prof A j = 0)
    (r : Fin (n+1)) : prof (trim A r) j = 0 := by
  rw [prof_eq] at z ⊢
  exact fun _ h => z _ ((skipAt_inj r).comp h)

theorem only_active {A : Arr F (n+1) (m+1)} (z : Bad A) (a : ¬multiple A)
    {j : Fin (m+1)} (v : prof A j ≠ 0) (r : Fin (n+1)) (w : A j r ≠ 0) :
    emptySpan (prof (trim A r)) := by
  have h (k : Fin (m+1)) (hk : k ≠ j) : prof (trim A r) k = 0 :=
    vanish_cut (by_contra fun g => a ⟨k,j,hk,g,v⟩) r
  have g : Bad (prepend (fun i => A i r) (trim A r)) := by
    have e : prepend (fun i => A i r) (trim A r) = fun i t => A i (swap 0 r t) :=
      funext fun i => head_cut (A i) r
    rw [e]
    exact fun _ b => z _ ((swap 0 r).injective.comp b)
  have t := (prepend_bad g).2
  intro k
  by_cases b : k=j
  · subst k
    funext u
    have e := congrFun t u
    rw [mix,sum_eq_single_of_mem j (mem_univ _) (by
      intro i _ hi
      rw [h i hi]
      exact mul_zero _)] at e
    exact (mul_eq_zero.mp e).resolve_left w
  exact h k b

theorem alone_trim {A : Arr F (n+1) (m+1)} (z : Bad A) (a : ¬multiple A)
    {δ : ℝ} (s : δ<1) (g : ¬column_sparse A δ) :
    δ ≤ av (fun r => ind (emptySpan (prof (trim A r)))) := by
  by_cases b : emptySpan (prof A)
  · have e (r) : emptySpan (prof (trim A r)) := fun i => vanish_cut (b i) _
    simp only [yes (e _),av_const];exact s.le
  obtain ⟨j,v⟩ := not_forall.mp b
  have u : δ ≤ weight (A j) := le_of_not_gt (fun h => g ⟨j,h⟩)
  exact u.trans (av_le fun r => ind_mono (only_active z a v r))

variable [Fintype F]
theorem trim_cost (F : Type) [Field F] [Fintype F] (e : m+d=n) (r : Fin (n+1)) :
    av (fun A : Arr F (n+1) (m+1) => ind (emptySpan (prof (trim A r)))) ≤
    (2/size F ^ d)*beta F n m := by
  let s := swap 0 r
  let p : Perm (Arr F (n+1) (m+1)) :=
    Equiv.piCongrRight (fun _ => s.symm.arrowCongr (Equiv.refl F))
  rw [av_via p,av_prepend]
  apply le_trans _ (empty_bound F e)
  apply av_le
  intro A
  have g (x : V F (m+1)) : trim (p (prepend x A)) r = A := by
    funext i j
    change add (x i) (A i) (s (swap 0 r j.succ)) = A i j
    simp [s]
  simp only [g,av_const,le_refl]

theorem alone_cost (F : Type) [Field F] [Fintype F] (e : m+d=n) {δ : ℝ}
    (a : 0<δ) (u : δ<1) :
    av (fun A : Arr F (n+1) (m+1) => ind (Bad A ∧ ¬multiple A ∧ ¬column_sparse A δ)) ≤
      (1/δ)*((2/size F ^ d)*beta F n m) := by
  have h (A : Arr F (n+1) (m+1)) :
      δ*ind (Bad A ∧ ¬multiple A ∧ ¬column_sparse A δ) ≤
        av (fun r => ind (emptySpan (prof (trim A r)))) := by
    by_cases v : Bad A ∧ ¬multiple A ∧ ¬column_sparse A δ
    · rw [yes v,mul_one]
      exact alone_trim v.1 v.2.1 u v.2.2
    rw [no v,mul_zero]
    exact av_nonneg fun _ => ind_nonneg _
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀' a,← av_mul]
  apply (av_le h).trans
  rw [av_swap]
  exact av_bound (trim_cost F e)
