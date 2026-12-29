module
public import P.Alone

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {n m k : ℕ} {p a : ℝ}
  {d : Fin (n+1) → Dist (Cell F)} {w : Fin (n+1) → ℝ}

def solo (v : Dist (Cell F)) (m : ℕ) := pr v (fun x => x.2=false) ^ m

omit [Field F] in
theorem alone_avg (i : Fin (n+1)) (d : Fin (n+1) → Dist (Cell F))
    (f : Arr (Cell F) n m → ℝ) :
    avg (table d m) (fun A => ind (empty (tr A i))*f (eraseRow i A)) =
      solo (d i) m * avg (table (cut i d) m) f := by
  rw [one_row d i (fun x B => ind (empty x)*f B)]
  simp only [avg_mul,avg_rmul,empty_flag]
  rw [avg_prod _ (fun (_ : Fin m) (x : Cell F) => ind (x.2=false))]
  simp [solo,pr]

omit [Field F] in
theorem alone_prob (i : Fin (n+1)) (d : Fin (n+1) → Dist (Cell F)) :
    pr (table d m) (alone i) = solo (d i) m * pr (table (cut i d) m) full := by
  simp only [pr,alone,ind_and]
  exact alone_avg i d (fun X => ind (full X))

theorem marked_zero (h : ∀ i, Good p (w i) (d i))
    (A : Arr (Cell F) (n+1) m) (i : Fin (n+1))
    (g : (table d m).wt A ≠ 0) (b : empty (tr A i)) : ∀ j, value A j i = 0 := by
  intro j
  apply (h i).loose _ _ (b j)
  exact fun v => g (prod_eq_zero (mem_univ j) (prod_eq_zero (mem_univ i) v))

theorem rescue_bound (h : ∀ i, Good p (w i) (d i))
    (i : Fin (n+1)) (e : m+k=n) (z : F) (r : k=0 ∨ z=0)
    (b : Early (cut i d) m k a) (y : V (Cell F) (n+1)) (c : clean (y i)) :
    |avg (table d m) (fun A => ind (alone i A)*score k z (add y A))| ≤
      a * pr (table d m) (alone i) := by
  let t := z/(y i).1
  let f := fun A : Arr (Cell F) (n+1) m => ind (alone i A)*score k z (add y A)
  let g := fun A : Arr (Cell F) (n+1) m => ind (empty (tr A i))*score k t (eraseRow i A)
  have j (A : Arr (Cell F) (n+1) m) (v : (table d m).wt A ≠ 0) :
      f A ≤ g A ∧ (k=0 → f A = g A) := by
    by_cases s : empty (tr A i)
    · by_cases u : full (eraseRow i A)
      · simp only [f,g,yes (show alone i A from ⟨s,u⟩),yes s,one_mul,t]
        exact forced_score y A i s c.1 c.2 u (marked_zero h A i v s) e z
      have q : score k t (eraseRow i A) = 0 := by simp [score,cover,u,ind]
      simp [f,g,alone,u,q,ind]
    simp [f,g,alone,s,ind]
  have y1 : |avg (table d m) f| ≤ |avg (table d m) g| := by
    have l := avg_support (table d m) (f:=f) (g:=g) fun A v => (j A v).1
    by_cases v : k=0
    · have u := avg_support (table d m) (f:=g) (g:=f) fun A x => ((j A x).2 v).ge
      rw [le_antisymm l u]
    have q : 0 ≤ avg (table d m) f := by
      apply avg_nonneg
      intro A
      simp only [f,score,rho,ite_eq_right v,sub_zero]
      exact mul_nonneg (ind_nonneg _) (mul_nonneg (ind_nonneg _) (ind_nonneg _))
    exact (abs_of_nonneg q).le.trans (l.trans (le_abs_self _))
  apply y1.trans
  have tp : k=0 ∨ t=0 := r.imp_right fun x => by simp [t,x]
  have nn : 0 ≤ solo (d i) m := pow_nonneg (pr_nonneg _ _) _
  rw [show avg (table d m) g = _ from alone_avg i d (score k t),abs_mul,
    abs_of_nonneg nn,alone_prob,mul_left_comm a]
  exact mul_le_mul_of_nonneg_left (b t tp) nn
