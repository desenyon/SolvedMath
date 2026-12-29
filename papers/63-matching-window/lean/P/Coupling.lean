module
public import P.Savings

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real Data
open scoped Classical
variable {n m : ℕ} {F : Type} [Field F] [Fintype F]
  {d : Fin (n+2) → Dist (Cell F)} {a b h : ℝ}

theorem bare_fuse (e : Perm (Fin (n+2))) (d : Fin (n+2) → Dist (Cell F)) (m : ℕ) :
    mergeL e (bareLaw d m) = bareLaw (fuseLaw e d) m := by
  funext j i
  cases i using Fin.cases <;> simp [bareLaw,mergeL,tr,fuseLaw,forget_couple]

def cpAvg (d : Fin n → Dist (Cell F)) (m : ℕ) (p : Dist (Fin n)) :=
  avg (entries (bareLaw d m)) (fun X => coll p (feat X))

theorem pair_value (p : Dist (Fin (n+2))) (f : Fin (n+2) → Fin (n+2) → ℝ)
    (diag : ∀ i, a ≤ f i i)
    (child : ∀ e : Perm (Fin (n+2)), pr (entries (bareLaw (fuseLaw e d) m)) Bad ≤
      f (e 0) (e (Fin.succ 0))) :
    cpAvg d m p ≤ blend p f + (1-a)*avg p p.wt := by
  let L := bareLaw d m
  have pair (i j : Fin (n+2)) : pr (entries L) (fun X => feat X i = feat X j) ≤
      f i j + (1-a)*ind (i=j) := by
    by_cases ne : i = j
    · subst j
      rw [yes rfl]
      exact (pr_le _ _).trans (by linarith [diag i])
    rw [no ne,mul_zero,_root_.add_zero]
    obtain ⟨e,he,he'⟩ := pair_perm (Ne.symm ne)
    have q := child e
    rw [← bare_fuse,he,he',pr,← merge_avg] at q
    refine le_trans ?_ q
    apply avg_le
    intro X
    apply ind_mono
    intro g
    have y : Agree X ⊥ (e (Fin.succ 0)) (e 0) := by
      intro r
      rw [he,he',g.symm,sub_self]
      exact zero_mem _
    exact fun r hr => merge_mem X e y r hr
  have j (i) : avg p (fun j => ind (i=j)) = p.wt i := by simp [avg,ind]
  unfold cpAvg coll
  rw [avg_comm]
  have q (i) : avg (entries L) (fun X => avg p (fun j => ind (feat X i=feat X j))) ≤
      avg p (f i) + (1-a)*p.wt i := by
    rw [avg_comm]
    refine (avg_le p (pair i)).trans ?_
    rw [avg_add,avg_mul,j]
  refine (avg_le p q).trans ?_
  rw [avg_add,avg_mul]
  exact le_rfl

theorem pair_off (p : Dist (Fin (n+2))) (f : Fin (n+2) → Fin (n+2) → ℝ)
    (diag : ∀ i, a ≤ f i i)
    (child : ∀ e : Perm (Fin (n+2)), pr (entries (bareLaw (fuseLaw e d) m)) Bad ≤
      f (e 0) (e (Fin.succ 0))) (u : avg p p.wt = 1/h) (v : 2 ≤ h)
    (y : 0 ≤ b) (g : blend p f ≤ a+b) :
    off h (cpAvg d m p) ≤ a+2*b := by
  have w := pair_value p f diag child
  rw [u] at w
  have e : 1/h ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) v
  rw [off,div_le_iff₀ (by linarith : 0 < 1-1/h)]
  linarith only [w,g,mul_le_mul_of_nonneg_left e y]
