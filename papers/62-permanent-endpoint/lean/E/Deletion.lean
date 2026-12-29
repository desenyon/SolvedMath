module
public import E.Three

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Equiv
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {n m : ℕ}

omit [Field F] in
theorem smaller_avg (e : Perm (Fin (n+3))) (L : Laws F (n+3) m)
    (f : Arr F n m → ℝ) :
    avg (entries L) (fun A => f (smaller e A)) = avg (entries (smaller e L)) f := by
  let g (B : Arr F m (n+3)) := f (tr fun i : Fin n => B i.succ.succ.succ)
  refine (transpose_avg L (fun B => g (fun i => B (e i)))).trans ?_
  let T := fun i => tr L (e i)
  change avg (joint (fun i => joint (tr L i))) (fun B => g (fun i => B (e i))) = _
  rw [perm_avg]
  change avg (entries T) g = _
  refine Eq.trans ?_ (transpose_avg (rest (rest (rest T))) f)
  rw [split_entries T,split_entries (rest T),split_entries (rest (rest T))]
  simp only [g,add_succ,avg_const]

theorem extra_mean (odd : (2:F) ≠ 0) (L : Laws F (n+3) m) {b : ℝ}
    (h : ∀ e : Perm (Fin (n+3)), pr (entries (smaller e L)) Bad ≤ b) :
    avg (entries L) (fun A => triples (extra A)) ≤
      3 * ((n+3:ℕ):ℝ)^2 + ((n+3:ℕ):ℝ)^3*b := by
  have pos := (pr_nonneg _ _).trans (h 1)
  have a (i j k : Fin (n+3)) : pr (entries L) (fun A => extra A i j k) ≤
      ind (i=j) + ind (i=k) + ind (j=k) + b := by
    have u := pr_le (entries L) (fun A => extra A i j k)
    by_cases x : i=j
    · rw [yes x]; linarith [ind_nonneg (i=k),ind_nonneg (j=k)]
    by_cases y : i=k
    · rw [yes y]; linarith [ind_nonneg (i=j),ind_nonneg (j=k)]
    by_cases z : j=k
    · rw [yes z]; linarith [ind_nonneg (i=j),ind_nonneg (i=k)]
    rw [no x,no y,no z,zero_add,zero_add,zero_add]
    obtain ⟨e,rfl,rfl,rfl⟩ := triple_perm x y z
    refine le_trans ?_ (h e)
    rw [pr,pr,← smaller_avg]
    exact avg_le _ fun A => ind_mono (extra_delete odd A e)
  have d (i : Fin (n+3)) : ∑ j, ind (i=j) = 1 := by
    rw [sum_eq_single_of_mem i (mem_univ _) (fun _ _ t => no t.symm),yes rfl]
  simp only [triples,avg_sum]
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => a i j k) ?_
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,d]
  exact le_of_eq (by ring)
