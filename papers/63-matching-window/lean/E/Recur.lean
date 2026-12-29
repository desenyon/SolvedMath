module
public import E.Fuse

@[expose] public section
noncomputable section
namespace Expo.Data
open Finset Equiv Real
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {m n k : ℕ} {D : Data}
  {w : Fin (n+3) → ℝ} {L : Laws F (n+3) (m+1)}

theorem recur (r : Ready D) (z : Interior D w) (odd : (2:F) ≠ 0) (g : Arc F D.c)
    (h : ∀ i, DecayLaw D.l (w i) (L 0 i)) (e : m+1+k=n+3)
    (mg : ∀ j : Perm (Fin (n+3)), Bound (mergeL j (rest L))
      (D.bill (reduceWt j w) m (k+1)))
    (la : Bound (rest L) (D.next (size (Fin (n+3))) m (k+1) (D.stock w)))
    (de : 3 ≤ k → ∀ j : Perm (Fin (n+3)), Bound (smaller j (rest L))
      (D.back (size (Fin (n+3))) m (k+1) (D.stock w))) :
    Bound L (D.forecast (size (Fin (n+3))) m (k+1) (D.stock w)) := by
  -- The matrix has n+3 rows throughout this step.
  have lay := z.layer r
  have np := size_pos (Fin (n+3))
  have hz := la.1 (by omega)
  have d : m+(k+1)=n+3 := by omega
  have sp : 1 ≤ (k:ℝ)+1 := by simp
  have p := z.room.rate r sp
  constructor
  · intro lt
    have hk : 1 ≤ k := by omega
    have b (j : Perm (Fin (n+3))) := (mg j).1 (by omega)
    obtain ⟨x,y⟩ := pair_bounds r z (le_refl (0:ℝ)) (fun j => by rw [_root_.add_zero];exact b j)
    rw [sub_zero] at x y
    rw [pr,split_entries]
    by_cases sm : k ≤ 2
    · have ss : (k:ℝ)+1 ≤ 3 := by exact_mod_cast (show k+1 ≤ 3 by omega)
      have a := avg_le (entries (rest L)) (fun W => short_cond odd lay (L 0) h g r.cp
        d (p.slow (by linarith)) hk W)
      simp only [avg_add,avg_mul,avg_const] at a
      exact fuse_short r z.room sp ss x y hz a
    have s4 : 4 ≤ (k:ℝ)+1 := by exact_mod_cast (show 4 ≤ k+1 by omega)
    have l : 3 ≤ k := by omega
    have f := distinct_mean r z b
    have a := avg_le (entries (rest L)) (fun W => adjusted r z (L 0) W _ sp
      (conditional odd lay (L 0) h W g d p l (z.leverage r p.ps)))
    simp only [avg_add,avg_mul,avg_off,avg_const] at a
    have j := extra_mean odd (rest L) (fun i => (de l i).1 (by omega))
    refine fuse_long r z.room s4 f y hz ?_ a
    simp only [size,Fintype.card_fin] at j ⊢
    refine (mul_le_mul_of_nonneg_left j (by positivity : 0 ≤ 16/((n+3:ℕ):ℝ)^4)).trans_eq ?_
    field_simp
    ring
  intro i v
  have mk : m = n+2 := by omega
  subst m
  have u : k = 0 := by omega
  subst k
  have b (j : Perm (Fin (n+3))) := (mg j).bad (k:=0) (Nat.add_zero _)
  obtain ⟨x,y⟩ := pair_bounds r z (one_div_pos.mpr (size_pos F)).le b
  have a := avg_le (entries (rest L)) (fun W => square_cond lay (L 0) h v g r.cp
    (by simpa using p.slow (by norm_num)) W)
  simp only [avg_add,avg_mul,avg_sub,avg_const] at a
  have eq : pr (entries L) (fun X => pm X = v) =
      avg (entries (rest L)) (fun W => pr (joint (L 0)) (fun y => pm (add y W) = v)) :=
    split_entries L _
  change |pr (entries L) (fun X => pm X = v) - 1/size F| ≤ _
  rw [eq,← avg_const (entries (rest L)) (1/size F),← avg_sub]
  apply (avg_abs _ _).trans
  apply fuse_short r z.room sp (by norm_num) x y hz
  rw [Nat.cast_zero,zero_add,mul_one]
  exact a
