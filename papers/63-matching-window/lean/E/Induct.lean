module
public import E.Recur

@[expose] public section
noncomputable section
namespace Expo.Data
open Finset Real Equiv
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {D : Data} {n m k : ℕ}

theorem case_interior (r : Ready D) {w : Fin n → ℝ} (z : Fits D w)
    {m s : ℝ} (mp : 0 ≤ m) (b : D.bill w m s < 1) :
    Interior D w ∧ D.wall (size (Fin n)) s ≤ 1 := by
  have v : size (Fin n) ≤ D.N := by
    have q := sum_le_sum (s:=univ) fun i _ => z.lower i
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at q
    exact q.trans z.sum
  unfold bill main at b
  have d := fund_pos (n:=size (Fin n)) r mp
  have y := stock_nn r z
  have u : D.wall (size (Fin n)) s < 1 := by linarith
  exact ⟨stock_interior r z (wall_room r v u)
    (by linarith [wall_pos D (size (Fin n)) s]),u.le⟩

theorem deletion_bill (r : Ready D) {w : Fin (n+3) → ℝ} (z : Interior D w)
    (j : Perm (Fin (n+3))) (hk : 3 ≤ k) (m : ℕ) :
    D.bill (dropWt j w) m (((k-2:ℕ):ℝ)+1) ≤
      D.back (size (Fin (n+3))) m (k+1) (D.stock w) := by
  have a : size (Fin (n+3)) - 3 = size (Fin n) := by simp [size]
  have q : (k+1:ℝ)-2 = ((k-2:ℕ):ℝ)+1 := by rw [Nat.cast_sub (by omega : 2 ≤ k)];push_cast;ring
  rw [bill,back,a,q,add_assoc]
  exact add_le_add le_rfl (triple_fee r z j)

theorem induction_bound (r : Ready D) (odd : (2:F) ≠ 0) (g : Arc F D.c)
    (m : ℕ) {w : Fin n → ℝ} (z : Fits D w) {L : Laws F n m}
    (h : Admits D w L) (e : m+k=n) : Bound L (D.bill w m (k+1)) := by
  induction m generalizing n k with
  | zero =>
    constructor
    · intro _
      have t : pr (entries L) Bad = 0 := by simp [pr,bad_empty]
      rw [t]
      exact add_nonneg (main_pos r (Nat.cast_nonneg _)) (stock_nn r z)
    intro u y
    have b : 1 ≤ D.bill w (0:ℕ) (k+1) := by
      by_contra! a
      have f := (case_interior r z (Nat.cast_nonneg _) a).1.room.floor r
      norm_num [size,← u] at f
    exact (trivial_bound L b).2 u y
  | succ m ih =>
    by_cases b : 1 ≤ D.bill w (m+1:ℕ) (k+1)
    · exact trivial_bound _ b
    obtain ⟨inside,y⟩ := case_interior r z (Nat.cast_nonneg _) (not_le.mp b)
    have a : 3 ≤ n := by
      have f := inside.room.floor r
      simp only [size,Fintype.card_fin] at f
      exact_mod_cast (show (3:ℝ) ≤ n by linarith)
    obtain ⟨n,rfl⟩ : ∃ j, n=j+3 := ⟨n-3,by omega⟩
    apply reduction r r.safe inside h
    intro M v fresh
    have d : (k+1:ℝ) ≤ 3 ∨ 4 ≤ (k+1:ℝ) := by
      exact_mod_cast (show k+1 ≤ 3 ∨ 4 ≤ k+1 by omega)
    have hi : (m+1:ℝ) ≤ size (Fin (n+3)) := by
      simp only [size,Fintype.card_fin]
      exact_mod_cast (show m+1 ≤ n+3 by omega)
    rw [Nat.cast_succ,bill]
    apply Bound.mono _ (forecast_le r inside.room (by simp) d (Nat.cast_nonneg m) hi y _)
    refine recur r inside odd g fresh e ?_ ?_ ?_
    · intro j
      exact ih (z.merge j) (v.merge r z j) (by omega : m+k=n+2)
    · have c := ih z v (by omega : m+(k+1)=n+3)
      rw [Nat.cast_succ] at c
      exact c
    intro low j
    have u := ih (z.drop j) (v.drop j) (by omega : m+(k-2)=n)
    exact u.mono (deletion_bill r inside j low m)
