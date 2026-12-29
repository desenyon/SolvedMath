module
public import E.Contraction

@[expose] public section
noncomputable section
namespace Expo.Data
open Finset Equiv
open scoped Classical
variable {D : Data} {I : Type} [Fintype I] {w : I → ℝ}

theorem diag_stock (r : Ready D) (z : Interior D w) (i : I) :
    D.stock w ≤ D.pairFee w i i := by
  have q : 1000 ≤ size I := z.room.floor r
  have p : 0 < size I-1 := by linarith
  have g : 0 ≤ mom w 4 := mom_nn w 2
  have d : thin (size I) (mom w 2) (mom w 4) ≤ thin (size I-1) (mom w 2) (mom w 4) := by
    have np := z.room.np r
    have e (a : ℝ) (h : 0 < a) :
        thin a (mom w 2) (mom w 4) = mom w 4/a^2 + (mom w 2)^2/a^3 := by
      rw [thin];field_simp
    rw [e _ np,e _ p]
    gcongr <;> linarith
  have u := mul_le_mul_of_nonneg_left d (scale_pos r).le
  have a := r.lp
  have b : 0 < w i := by linarith [z.lower i]
  rw [pairFee,mergedLight,lossMom,ite_eq_left rfl,lossMom,ite_eq_left rfl,sub_zero,sub_zero,
    stock,thinFee]
  linarith only [u,show 0 ≤ 2/(D.N^2*D.l)*w i*w i by positivity]

variable {F : Type} [Field F] [Fintype F] {m n : ℕ} {L : Laws F (n+2) m}
  {v : Fin (n+2) → ℝ} {a s : ℝ}

theorem paid_collision (r : Ready D) (z : Interior D v)
    (h : ∀ e : Perm (Fin (n+2)), pr (entries (mergeL e L)) Bad ≤ a+D.stock (reduceWt e v)) :
    avg (entries L) (fun X => coll (flat _) (feat X)) ≤
      a+blend (flat _) (D.pairFee v) + (1-(a+D.stock v))*(1/size (Fin (n+2))) := by
  let p := flat (Fin (n+2))
  let t := 1-(a+D.stock v)
  have pair (i j : Fin (n+2)) : pr (entries L) (fun X => feat X i = feat X j) ≤
      a + D.pairFee v i j + t*ind (i=j) := by
    by_cases ne : i = j
    · subst j
      rw [yes rfl]
      apply (pr_le _ _).trans
      unfold t
      linarith only [diag_stock r z i]
    rw [no ne,mul_zero,_root_.add_zero]
    obtain ⟨e,he,he'⟩ := pair_perm (Ne.symm ne)
    have b := h e
    rw [pair_actual,he,he',pr,← merge_avg] at b
    refine le_trans ?_ b
    apply avg_le
    intro X
    apply ind_mono
    intro g
    have y : Agree X ⊥ (e (Fin.succ 0)) (e 0) := by
      intro r
      rw [he,he',g.symm,sub_self]
      exact zero_mem _
    exact fun r hr => merge_mem X e y r hr
  have diag (i) : avg p (fun j => ind (i=j)) = p.wt i := by
    simp [avg,ind]
  unfold coll
  rw [avg_comm]
  have q (i) : avg (entries L) (fun X => avg p (fun j => ind (feat X i=feat X j))) ≤
      a + avg p (D.pairFee v i) + t*(1/size (Fin (n+2))) := by
    rw [avg_comm]
    refine (avg_le p (pair i)).trans ?_
    rw [avg_add,avg_add,avg_const,avg_mul,diag]
    exact le_rfl
  refine (avg_le p q).trans ?_
  rw [avg_add,avg_add,avg_const,avg_const]
  exact le_rfl

def off (n x : ℝ) := (x-1/n)/(1-1/n)

theorem distinct_mean (r : Ready D) (z : Interior D v)
    (h : ∀ e : Perm (Fin (n+2)), pr (entries (mergeL e L)) Bad ≤
      D.bill (reduceWt e v) m s) :
    off (size (Fin (n+2))) (avg (entries L) (fun X => coll (flat _) (feat X))) ≤
      D.left (size (Fin (n+2))) m s (D.stock v) := by
  let N := size (Fin (n+2))
  have g : 1/N ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
    ((by norm_num : (2:ℝ) ≤ 1000).trans (z.room.floor r))
  have u (e : Perm (Fin (n+2))) : pr (entries (mergeL e L)) Bad ≤
      D.main (N-1) m s + D.stock (reduceWt e v) := by
    rw [show N-1 = size (Fin (n+1)) by simp [N,size];ring]
    exact h e
  have b : blend (flat _) (D.pairFee v) ≤ D.stock v + 102*D.leak N := by
    rw [leak,← mul_div_assoc]
    exact uniform_pair r z
  have x : 0 < D.leak N := z.room.leak_pos r
  rw [off,div_le_iff₀ (show 0 < 1-1/N by linarith),left]
  change _ - 1/N ≤ (D.main (N-1) m s+D.stock v+204*D.leak N)*(1-1/N)
  have t := paid_collision r z u
  unfold N at *
  linarith only [t,b,mul_le_mul_of_nonneg_right g x.le]
