module
public import P.Marks

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {m n : ℕ}
variable {p : ℝ} (e : Perm (Fin (n+2))) {w : Fin (n+2) → ℝ}
  {d : Fin (n+2) → Dist (Cell F)}

theorem good_fuse (h : ∀ i, Good p (w i) (d i)) :
    ∀ i, Good p (reduceWt e w i) (fuseLaw e d i) := by
  intro i
  cases i using Fin.cases with
  | zero => exact (h _).merge (h _)
  | succ i => exact h _

theorem fuse_avg (d : Fin (n+2) → Dist (Cell F))
    (f : Arr (Cell F) (n+1) m → ℝ) :
    avg (table d m) (fun A => f (fuse e A)) = avg (table (fuseLaw e d) m) f := by
  let g (B : Arr (Cell F) m (n+2)) :=
    f (tr (add (fun j => combine (B 0 j,B (Fin.succ 0) j)) (fun i => B i.succ.succ)))
  let L : Laws (Cell F) (n+2) m := fun _ => d
  refine (transpose_avg L (fun B => g (fun i => B (e i)))).trans ?_
  let T := fun i => tr L (e i)
  change avg (joint (fun i => joint (tr L i))) (fun B => g (fun i => B (e i))) = _
  rw [perm_avg]
  change avg (entries T) g = _
  let U := tr (fun _ : Fin m => fuseLaw e d)
  refine Eq.trans ?_ (transpose_avg U f)
  rw [split_entries T,split_entries U,split_entries (rest T)]
  have hr : rest U = rest (rest T) := rfl
  rw [hr]
  apply avg_eq
  intro A
  simp only [g,add_zero,add_succ]
  rw [avg_comm]
  exact zip_joint (T 0) (T (Fin.succ 0)) (fun _ => combine) (fun z => f (tr (add z A)))

def clear (A : Arr (Cell F) n m) := live A ∧ Bad (value A)
def miss (d : Fin n → Dist (Cell F)) (m : ℕ) := pr (table d m) clear

omit [Fintype F] in
theorem empty_bad {A : Arr (Cell F) n m} (i : Fin m) (h : (value A) i = 0) :
    Bad (value A) := by
  intro r _
  rw [minor,pm,Matrix.permanent]
  apply sum_eq_zero
  intro σ _
  apply prod_eq_zero (mem_univ (σ.symm i))
  simp [Matrix.of_apply,h]

theorem miss_split {w : Fin n → ℝ} {d : Fin n → Dist (Cell F)}
    (h : ∀ i, Good p (w i) (d i)) (m : ℕ) :
    miss d m = pr (entries (bareLaw d m)) Bad - (1-(1-blank p (total w))^m) := by
  have e : pr (entries (bareLaw d m)) Bad =
      avg (table d m) (fun A => ind (Bad (value A))) :=
    (value_avg d m (fun X => ind (Bad X))).symm
  rw [e,← live_prob h m,miss,pr,pr,← avg_const (table d m) 1,← avg_sub,← avg_sub]
  unfold avg
  apply sum_congr rfl
  intro A _
  by_cases z : (table d m).wt A=0
  · rw [z,zero_mul,zero_mul]
  by_cases g : live A
  · simp [clear,g]
  have b : Bad (value A) := by
    have a := g
    unfold live at a
    push Not at a
    obtain ⟨i,u⟩ := a
    apply empty_bad i
    exact empty_value h (fun v => z (prod_eq_zero (mem_univ i) v)) u
  simp [clear,g,b]
