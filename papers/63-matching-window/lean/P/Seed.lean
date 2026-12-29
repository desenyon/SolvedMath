module
public import P.Cell

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {p w z : ℝ}

theorem forget_seed (F : Type) [Field F] [Fintype F] (h : 0 ≤ p) (u : p ≤ 1) :
    forget (seed F h u) = coin F p h u := by
  apply dist_ext
  intro f
  rw [forget,seed,push_avg,push_avg]
  rfl

theorem blank_one (t : p < 1) : blank p 1 = 1-p := by
  rw [blank,gap,mul_one,neg_neg,exp_log (by linarith : 0 < 1-p)]

theorem good_seed (F : Type) [Field F] [Fintype F] (h : 0 ≤ p) (u : p ≤ 1)
    (s : p ≤ 1/2) : Good p 1 (seed F h u) := by
  refine ⟨fun _ _ _ => rfl,le_rfl,Or.inl rfl,?_,?_,?_,?_,?_⟩
  · rw [forget_seed]
    exact coin_decay h u
  · intro D _ t i
    rw [forget_seed]
    simp only [coin]
    have c := Data.edge_init D
    by_cases g : i=0
    · subst i; simp; linarith
    rw [no g,mul_zero,zero_add]
    exact (mul_le_of_le_one_right h (ind_le_one _)).trans (by linarith)
  · intro x h' g
    by_contra v
    apply h'
    change avg (coin F p h u) (fun y => ind (flag y=x)) = 0
    have e (y : F) : flag y ≠ x := by
      rintro rfl
      simp [flag] at g v
      exact v g
    simp [e]
  · rw [pr,seed,push_avg,blank_one (by linarith)]
    have a (x : F) : ind ((flag x).2=false) = ind (x=0) := by simp [flag]
    simp only [a]
    simp [avg,coin,ind]

  · intro _ x h' g e
    apply h'
    change avg (coin F p h u) (fun y => ind (flag y=x)) = 0
    have nev (y : F) : flag y ≠ x := by
      rintro rfl
      simp [flag] at g e
      exact g e
    simp [nev]

variable {n m : ℕ}

def value (A : Arr (Cell F) n m) : Arr F n m := fun j i => (A j i).1
def table (d : Fin n → Dist (Cell F)) (m : ℕ) := entries (fun _ : Fin m => d)
def bareLaw (d : Fin n → Dist (Cell F)) (m : ℕ) : Laws F n m :=
  fun _ i => forget (d i)

omit [Field F] in
theorem value_avg (d : Fin n → Dist (Cell F)) (m : ℕ) (g : Arr F n m → ℝ) :
    avg (table d m) (fun A => g (value A)) = avg (entries (bareLaw d m)) g := by
  unfold table entries value
  rw [push_joint_avg (fun _ : Fin m => joint d) (fun _ x i => (x i).1)]
  simp only [push_joint d (fun _ => Prod.fst)]
  rfl

omit [Field F] in
theorem table_split (d : Fin n → Dist (Cell F)) (f : Arr (Cell F) n (m+1) → ℝ) :
    avg (table d (m+1)) f =
      avg (table d m) (fun A => avg (joint d) (fun x => f (add x A))) :=
  split_entries (fun _ => d) f
