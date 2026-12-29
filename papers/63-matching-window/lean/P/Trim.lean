module
public import P.LateInduct

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Real Data Function Finset Equiv
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {n m : ℕ} {p H : ℝ}

theorem cut_entries (d : Fin (n+1) → Dist (Cell F)) (m : ℕ) (i : Fin (n+1)) :
    pr (entries (bareLaw d m)) Bad ≤ pr (entries (bareLaw (cut i d) m)) Bad := by
  have a := value_avg d m (fun A => ind (Bad A))
  have b := value_avg (cut i d) m (fun A => ind (Bad A))
  rw [pr,pr,← a,← b]
  have g := one_row d i (m:=m) (fun _ A => ind (Bad (value A)))
  rw [avg_const] at g
  rw [← g]
  apply avg_le
  intro A
  apply ind_mono
  intro h j t
  exact h (skipAt i ∘ j) ((skipAt_inj i).comp t)

theorem light_cut (w : Fin (n+1) → ℝ) (i : Fin (n+1)) (h : w i < H) :
    lightCount H (cut i w) = lightCount H w - 1 := by
  have g := cut_sum i (fun j => ind (w j < H))
  rw [yes h] at g
  exact g

structure Trim (H : ℝ) (w : Fin n → ℝ) (v : Fin m → ℝ) : Prop where
  big : ∀ i, H ≤ v i
  count : size (Fin m) = size (Fin n) - lightCount H w
  total : Expo.total v ≤ Expo.total w
  lost : Expo.total w - H*lightCount H w ≤ Expo.total v
  sq : sqWt v ≤ sqWt w
  mom : Expo.mom v 4 ≤ Expo.mom w 4

theorem trim {w : Fin n → ℝ} {d : Fin n → Dist (Cell F)}
    (h : ∀ i, Good p (w i) (d i)) (H : ℝ) (m : ℕ) :
    ∃ (j : ℕ) (v : Fin j → ℝ) (e : Fin j → Dist (Cell F)),
      (∀ i, Good p (v i) (e i)) ∧ Trim H w v ∧
      pr (entries (bareLaw d m)) Bad ≤ pr (entries (bareLaw e m)) Bad := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases a : ∀ i, H ≤ w i
    · have g : lightCount H w = 0 := sum_eq_zero fun i _ => no (not_lt.mpr (a i))
      exact ⟨n,w,d,h,⟨a,by rw [g,sub_zero],le_rfl,by rw [g,mul_zero,sub_zero],le_rfl,le_rfl⟩,le_rfl⟩
    push Not at a
    obtain ⟨i,u⟩ := a
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      obtain ⟨j,v,e,y,t,b⟩ := ih n (Nat.lt_succ_self _) (w:=cut i w) (d:=cut i d)
        (fun j => h (skipAt i j))
      refine ⟨j,v,e,y,⟨t.big,?_,?_,?_,?_,?_⟩,(cut_entries d m i).trans b⟩
      · rw [t.count,light_cut _ i u]
        simp [size];ring
      · apply t.total.trans
        rw [cut_total];linarith [(h i).low]
      · apply le_trans _ t.lost
        rw [cut_total,light_cut _ i u];linarith
      · apply t.sq.trans
        rw [cut_square];exact sub_le_self _ (sq_nonneg _)
      apply t.mom.trans
      have r : mom (cut i w) 4 = mom w 4 - (1/w i)^4 :=
        cut_sum i (fun j => (1/w j)^4)
      rw [r]
      exact sub_le_self _ (by positivity)
