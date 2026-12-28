module
public import E.Budget
public import E.Recur
public import E.Reduction

@[expose] public section
noncomputable section
namespace Expo.Data
open Finset Real Equiv
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {D : Data} {n m k : ℕ}

theorem decrease (D : Data) (w : Fin (n+3) → ℝ) (j : Perm (Fin (n+3))) (m k : ℕ) :
    D.bound ((n+2:ℕ):ℝ) m k (total (reduceWt D.B j w)) =
    D.bound (((n+3:ℕ):ℝ)-1) m k (total w) +
      D.factor m*D.tax*D.spill (w (j 0)) (w (j (Fin.succ 0))) := by
  rw [reduce_total,show ((n+2:ℕ):ℝ) = ((n+3:ℕ):ℝ)-1 by push_cast;ring]
  unfold bound raw
  ring

theorem decrease_three (r : Ready D) {w : Fin (n+3) → ℝ} (h : Fits D w)
    (j : Perm (Fin (n+3))) (m k : ℕ) :
    D.bound n m k (total (dropWt j w)) ≤
      2*D.bound ((n+3:ℕ):ℝ) m (k+2) (total w) := by
  have e : total w - total (dropWt j w) ≤ 3*D.B := by
    rw [drop_total]
    linarith only [h.upper (j 0),h.upper (j (Fin.succ 0)),h.upper (j (Fin.succ (Fin.succ 0)))]
  have b := raw_triple r ((n+3:ℕ):ℝ) k h.cap e
  rw [show ((n+3:ℕ):ℝ)-3=n by push_cast; ring] at b
  rw [bound,bound,mul_left_comm]
  exact mul_le_mul_of_nonneg_left b (exp_pos _).le

theorem induction_bound (r : Ready D) (safeD : safe D) (odd : (2:F) ≠ 0) (g : Arc F D.c)
    (m : ℕ) {w : Fin n → ℝ} (z : Fits D w) {L : Laws F n m}
    (h : Admits D w L) (e : m+k=n) : Bound L (D.bound n m k (total w)) := by
  induction m generalizing n k with
  | zero =>
    constructor
    · intro _
      have t : pr (entries L) Bad = 0 := by simp [pr,bad_empty]
      rw [t]
      exact bound_nn r _ _ _ z.cap
    intro u y
    have b : (n:ℝ) ≤ D.e*D.N := by rw [← u,Nat.cast_zero];exact (mul_pos r.ep r.Np).le
    have s : (k:ℝ) ≤ D.N := by simpa [← e] using (z.floor.trans z.cap)
    exact (trivial_bound L (early r 0 k z.cap s (Or.inl b))).2 u y
  | succ m ih =>
    have s : (k:ℝ) ≤ D.N :=
      (show (k:ℝ) ≤ n by exact_mod_cast (show k ≤ n by omega)).trans (z.floor.trans z.cap)
    by_cases y : D.e*D.N ≤ n ∧ (1-D.e)*D.N ≤ total w
    · have a : 3 ≤ n := by
        exact_mod_cast (show (3:ℝ) ≤ n by linarith only [r.nb,y.1])
      obtain ⟨n,rfl⟩ : ∃ j, n=j+3 := ⟨n-3,by omega⟩
      have inside : Interior D w := ⟨z,y.1,y.2⟩
      apply reduction r safeD z h
      intro L b fresh
      have ha := bound_nn r (((n+3:ℕ):ℝ)-1) m k z.cap
      have ht := mul_nonneg (show 0 ≤ D.factor m from (exp_pos _).le) (tax_pos r).le
      have hp := mul_nonneg (show (0:ℝ) ≤ 2 by norm_num)
        (bound_nn r ((n+3:ℕ):ℝ) m k z.cap)
      have c := ih z b (by omega : m+(k+1)=n+3)
      apply Bound.mono _ (budget r m k inside.many (inside.mist_le r) z.cap)
      apply recur r inside odd g fresh e ha ht hp _ c
      · intro d j
        have low : 3 ≤ k := by
          exact_mod_cast (show (3:ℝ) ≤ k by linarith only [r.cutoff,d])
        have u := ih (z.drop j) (b.drop j) (by omega : m+(k-2)=n)
        have q := u.mono (decrease_three r z j m (k-2))
        rwa [Nat.sub_add_cancel (by omega : 2 ≤ k)] at q
      intro j
      have q := ih (z.merge r j) (b.merge r z j) (by omega : m+k=n+2)
      rwa [decrease] at q
    apply trivial_bound
    apply early r _ _ z.cap s
    push Not at y
    exact or_iff_not_imp_left.mpr fun q => (y (le_of_not_ge q)).le

theorem result (r : Ready D) (safeD : safe D) (odd : (2:F) ≠ 0) (g : Arc F D.c)
    (eq : D.N=(n:ℝ)) {L : Laws F n n} (p : ∀ i j, CeilLaw D.temp (L i j)) (y : F) :
    |pr (entries L) (fun X => pm X = y) - 1/size F| ≤
      exp (100/D.e) * (D.wall D.N 0 + D.toll 0 + D.margin) := by
  have a : total (fun _ : Fin n => (1:ℝ)) = D.N := by simp [total,eq]
  have z : Fits D (fun _ : Fin n => (1:ℝ)) := ⟨fun _ => le_rfl,fun _ => r.bu,a.le⟩
  have d := (induction_bound r safeD odd g n z (L:=L) (fun i j x => (p i j x).trans (by linarith [edge_init D])) (Nat.add_zero n)).2 rfl y
  have e := r.ep
  have b := r.Np
  rw [bound,factor,raw,a,← eq,sub_self,mul_zero,_root_.add_zero,
    show 100*D.tax*D.N=100/D.e by unfold tax;field_simp] at d
  exact d
