module
public import E.Step

@[expose] public section
noncomputable section
namespace Expo.Data
open Finset Equiv Real
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {m n k : ℕ} {D : Data}
  {w : Fin (n+3) → ℝ} {L : Laws F (n+3) (m+1)} {A C T t : ℝ}

theorem recur (r : Ready D) (z : Interior D w) (odd : (2:F) ≠ 0) (g : Arc F D.c)
    (h : ∀ i, DecayLaw D.l (w i) (L 0 i)) (e : m+1+k=n+3) (ha : 0 ≤ A) (ht : 0 ≤ t) (hp : 0 ≤ T)
    (mg : ∀ j : Perm (Fin (n+3)), Bound (mergeL j (rest L))
      (A + t*D.spill (w (j 0)) (w (j (Fin.succ 0)))))
    (la : Bound (rest L) C)
    (de : (k:ℝ)+1 > D.K → ∀ j : Perm (Fin (n+3)), Bound (smaller j (rest L)) T) :
    Bound L (D.step ((n+3:ℕ):ℝ) k A C T t) := by
  have lay := z.layer r
  have np : 0 < ((n+3:ℕ):ℝ) := by positivity
  have hz := la.1 (by omega)
  have hq := r.Np
  have vn : 0 ≤ 16/((n+3:ℕ):ℝ)*T + 48/((n+3:ℕ):ℝ)^2 + 1/D.N^2 := by positivity
  constructor
  · intro lt
    have hk : 1 ≤ k := by omega
    have b (j : Perm (Fin (n+3))) := (mg j).1 (by omega)
    obtain ⟨x,y⟩ := pair_bounds r z ha ht b
    rw [pr,split_entries]
    by_cases s : (k:ℝ)+1 ≤ D.K
    · have a := avg_le (entries (rest L)) (fun W => short_cond odd lay (L 0) h g r.cp
        (by omega : m+(k+1)=n+3) (r.short s) hk W)
      simp only [avg_add,avg_mul,avg_const] at a
      exact fuse r np ht (z.mist_le r) rfl k (by rwa [fee,ite_eq_left s] : avg (entries (rest L))
        (fun W => coll (flat _) (feat W)) ≤ A+t*(1/(D.e^2*D.B))+D.fee ((n+3:ℕ):ℝ) k)
        y hz vn (by rw [stay,ite_eq_left s,_root_.add_zero]; exact a)
    have l : 3 ≤ k := by
      have : (3:ℝ) ≤ k := by linarith [r.cutoff]
      exact_mod_cast this
    have a := avg_le (entries (rest L)) (fun W => long_cond lay (L 0) h
      (by omega : m+(k+1)=n+3) W)
    simp only [avg_add,avg_mul,avg_sub,avg_const] at a
    have j := extra_mean odd (rest L) (fun u => (de (not_le.mp s) u).1 (by omega))
    have d : exp (-(D.e^2/8)*(k+1:ℝ)) ≤ 1/D.N^2 := by
      apply le_trans _ r.tail
      rw [exp_le_exp]
      exact mul_le_mul_of_nonpos_left (not_le.mp s).le (neg_nonpos.mpr (by positivity))
    have q : 16/((n+3:ℕ):ℝ)^4 * avg (entries (rest L)) (fun W => triples (extra W)) +
        exp (-(D.e^2/8)*(k+1:ℝ)) ≤
        16/((n+3:ℕ):ℝ)*T + 48/((n+3:ℕ):ℝ)^2 + 1/D.N^2 := by
      apply add_le_add _ d
      refine (mul_le_mul_of_nonneg_left j (by positivity : 0 ≤ 16/((n+3:ℕ):ℝ)^4)).trans_eq ?_
      field_simp
      ring
    apply fuse r np ht (z.mist_le r) rfl k (x:=avg (entries (rest L))
      (fun W => coll (flat _) (feat W)) - 1/((n+3:ℕ):ℝ)) _ y hz q
    · rw [stay,ite_eq_right s,← add_assoc _ (16/_*_)]
      exact a
    rw [fee,ite_eq_right s]
    linarith only [x]
  intro i v
  have mk : m = n+2 := by omega
  subst m
  have u : k = 0 := by omega
  subst k
  have b (j : Perm (Fin (n+3))) :
      pr (entries (mergeL j (rest L))) Bad ≤
      A + 1/size F + t*D.spill (w (j 0)) (w (j (Fin.succ 0))) := by
    have a := (mg j).bad (Nat.add_zero _)
    rw [ite_eq_left rfl] at a
    linarith only [a]
  obtain ⟨x,y⟩ := pair_bounds r z (add_nonneg ha (one_div_pos.mpr (size_pos F)).le) ht b
  have a := avg_le (entries (rest L)) (fun W => square_cond lay (L 0) h v g r.cp r.low W)
  simp only [avg_add,avg_mul,avg_sub,avg_const] at a
  have eq : pr (entries L) (fun X => pm X = v) =
      avg (entries (rest L)) (fun W => pr (joint (L 0)) (fun y => pm (add y W) = v)) :=
    split_entries L _
  change |pr (entries L) (fun X => pm X = v) - 1/size F| ≤ _
  rw [eq,← avg_const (entries (rest L)) (1/size F),← avg_sub]
  apply (avg_abs _ _).trans
  have s : ((0:ℕ):ℝ)+1 ≤ D.K := by push_cast;linarith [r.cutoff]
  apply fuse r np ht (z.mist_le r) rfl 0
    (x:=avg (entries (rest L)) (fun W => coll (flat _) (feat W)) - 1/size F)
    (y:=avg (entries (rest L)) (fun W => coll (z.bias r) (feat W)) - 1/size F) _ _ hz vn
  · rw [stay,ite_eq_left s,Nat.cast_zero,zero_add,mul_one,_root_.add_zero]
    exact a
  · rw [fee,ite_eq_left s]
    linarith only [x]
  linarith only [y]
