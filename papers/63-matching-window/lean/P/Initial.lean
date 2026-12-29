module
public import P.Front

@[expose] public section
noncomputable section
namespace Expo.Poisson.Front
open Finset Function Equiv Real Data
open scoped Classical
variable {G : Front} {F : Type} [Field F] [Fintype F] {n m k : ℕ}

def Claim (G : Front) (F : Type) [Field F] [Fintype F] (m : ℕ) :=
  ∀ {n k : ℕ} {w : Fin n → ℝ} {d : Fin n → Dist (Cell F)},
    (∀ i, Good G.p (w i) (d i)) → total w ≤ G.N →
    G.R-1 ≤ size (Fin n) → m+k=n → k ≤ G.S → Early d m k (G.bound w m k)

theorem next {w : Fin (n+2) → ℝ} {d : Fin (n+2) → Dist (Cell F)}
    (r : G.Ok) (odd : (2:F) ≠ 0) (g : Arc F G.D.c)
    (ih : Claim G F m) (h : ∀ i, Good G.p (w i) (d i)) (b : total w ≤ G.N)
    (y : G.R < size (Fin (n+2))) (e : m+1+k=n+2) (low : k < G.S) :
    Early d (m+1) k (G.bound w (m+1) k) := by
  have z : Room G.D (size (Fin (n+2))) :=
    ⟨(size_le h).trans (b.trans r.start),r.thick.trans
      (mul_le_mul_of_nonneg_left y.le r.ready.lp.le)⟩
  have l : (k+1:ℝ) ≤ G.S := by exact_mod_cast low
  have q : G.R-G.S ≤ (m:ℝ) := by
    have j : (m:ℝ)+1+k = size (Fin (n+2)) := by simp [size];exact_mod_cast e
    linarith
  have x : G.R-1 ≤ size (Fin (n+1)) := by rw [size_next];linarith
  rw [tick _ _ _ _ q]
  refine round_step r.ready z h r.low r.high r.decay odd g (by omega) (l.trans r.cap)
    (r.half.trans y.le) b r.start r.up r.uc r.pp r.pos (r.clk m)
    (r.error q) (r.noise_le (by linarith [(Nat.cast_nonneg G.S : 0 ≤ (G.S:ℝ))]))
    ?_ ?_ ?_
  · intro j
    exact ih (k:=k) (good_fuse j h) (by rw [reduce_total];exact b) x (by omega) low.le
  · have t := ih (k:=k+1) h b (by linarith) (by omega) low
    simpa only [bound,Nat.cast_add,Nat.cast_one] using t
  intro i
  exact ih (k:=k) (w:=cut i w) (fun j => h (skipAt i j))
    (by rw [cut_total];linarith [(h i).low]) x (by omega) low.le

theorem initial (r : G.Ok) (odd : (2:F) ≠ 0) (g : Arc F G.D.c)
    (exit : G.Exit F) (m : ℕ) : Claim G F m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n k w d h b y e low
    have q : (k:ℝ) ≤ G.S := by exact_mod_cast low
    by_cases t : size (Fin n) ≤ G.R
    · apply early_unit
      have j := r.stop _ (k+1) y t (by simp) (by linarith)
      unfold bound quoteAt
      linarith only [j,bank_nn r.ready b (zero_le_one.trans r.pp),r.clk m]
    have z := not_le.mp t
    rcases eq_or_lt_of_le low with eq|ll
    · subst k;exact exit h b z e
    have j : G.S+2 < n := by
      have b' := r.floor.trans_lt z
      simp only [size,Fintype.card_fin] at b'
      exact_mod_cast b'
    obtain ⟨a,rfl⟩ : ∃ a, n=a+2 := ⟨n-2,by omega⟩
    obtain ⟨s,rfl⟩ : ∃ s, m=s+1 := ⟨m-1,by omega⟩
    exact next r odd g (ih s (Nat.lt_succ_self s)) h b z e ll
