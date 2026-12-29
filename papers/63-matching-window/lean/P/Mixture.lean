module
public import P.Asymptotic
public import E.Graph

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Filter Real Finset
open scoped Classical Topology

variable {n m : ℕ} {F : Type} [Field F] [Fintype F] {p : ℝ}

def mark (X : Arr F n m) := fun j i => flag (X j i)

theorem mark_avg (h : 0 ≤ p) (u : p ≤ 1) (f : Arr (Cell F) n n → ℝ) :
    avg (entries (graphLaw F n h u)) (fun X => f (mark X)) =
      avg (table (fun _ : Fin n => seed F h u) n) f := by
  unfold table entries graphLaw seed mark
  rw [push_joint_avg (fun _ : Fin n => joint (fun _ : Fin n => coin F p h u))
    (fun _ x i => flag (x i))]
  simp only [push_joint (fun _ : Fin n => coin F p h u) (fun _ => flag)]

omit [Fintype F] in
theorem inactive {X : Arr F n n} (a : ¬cover (mark X)) : pm X = 0 := by
  by_contra b
  have e (A : Arr F n n) (h : pm A ≠ 0) : live (mark A) := by
    intro j g
    apply h
    rw [pm,Matrix.permanent]
    apply sum_eq_zero
    intro σ _
    apply prod_eq_zero (mem_univ (σ.symm j))
    simpa [mark,flag,Matrix.of_apply] using g (σ.symm j)
  exact a ⟨e X b,e (tr X) (by rwa [pm_tr])⟩

def testSq (z : F) (A : Arr (Cell F) n n) :=
  ind (cover A) * (ind (pm (value A)=z)-1/size F)
def bias (d : Fin n → Dist (Cell F)) (z : F) :=
  avg (table d n) (testSq z)

def mixLaw (z : F) (r : ℝ) := (1-r)*ind (z=0)+r/size F

theorem mixture (h : 0 ≤ p) (u : p ≤ 1) (z : F) :
    law F n p z = mixLaw z (pr (table (fun _ : Fin n => seed F h u) n) cover) +
      bias (fun _ : Fin n => seed F h u) z := by
  let d := fun _ : Fin n => seed F h u
  have e (X : Arr F n n) :
      ind (pm X=z) = mixLaw z (ind (cover (mark X))) + testSq z (mark X) := by
    have g : value (mark X) = X := rfl
    rw [mixLaw,testSq,g]
    by_cases a : cover (mark X)
    · rw [yes a];ring
    rw [no a,inactive a]
    simp [eq_comm]
  rw [graph_law h u,pr]
  simp only [e,avg_add]
  rw [mark_avg h u (fun A => mixLaw z (ind (cover A))),mark_avg h u (testSq z)]
  simp only [bias,pr,mixLaw,div_eq_mul_inv,avg_add,avg_rmul,avg_sub,avg_const]

variable {a : ℕ → ℝ} {c : ℝ}

theorem from_bias (h : Window a c) (z : ℕ → F)
    (e : Tendsto (fun n => bias (fun _ : Fin n => seed F (h.1 n) (h.2.1 n)) (z n))
      atTop (𝓝 0)) :
    Tendsto (fun n => law F n (a n) (z n) - mixLaw (z n) (noHole c))
      atTop (𝓝 0) := by
  let r := fun n => pr (table (fun _ : Fin n => seed F (h.1 n) (h.2.1 n)) n) cover
  have b : Tendsto (fun n => r n-noHole c) atTop (𝓝 0) := by
    simpa only [sub_self] using (h.both F).sub_const (noHole c)
  have t : Tendsto (fun n => (r n-noHole c)*ind (z n=0)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a:=fun n => |r n-noHole c|)
    · filter_upwards with n
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (ind_nonneg _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (ind_le_one _)
    simpa using b.abs
  have u := ((b.div_const (size F)).sub t).add e
  rw [zero_div,sub_zero,_root_.add_zero] at u
  apply u.congr'
  filter_upwards with n
  rw [mixture (h.1 n) (h.2.1 n)]
  unfold r mixLaw
  ring
