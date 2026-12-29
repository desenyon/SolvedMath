module
public import P.Late

@[expose] public section
noncomputable section
namespace Expo.Poisson.Stage
open Real Data Function Finset Equiv
open scoped Classical
variable {G : Stage} {n m j k : ℕ} {F : Type} [Field F] [Fintype F]

structure Range (G : Stage) (w : Fin n → ℝ) (j : ℕ) : Prop extends Fits G.D w where
  start : G.D.l*size (Fin n) ≤ G.D.C
  lowerX : G.ε-3*G.D.l ≤ G.D.l*size (Fin n)
  few : mom w 4 ≤ G.W
  single : singles w ≤ j

def Exit (G : Stage) (F : Type) [Field F] [Fintype F] (j : ℕ) :=
  ∀ {n m k : ℕ} {w : Fin n → ℝ} {d : Fin n → Dist (Cell F)},
    (∀ i, Good G.p (w i) (d i)) → G.Range w j → G.D.l*size (Fin n) < G.ε →
    m+k=n → G.trend (size (Fin n)) (k+1) ≤ 1 → G.charge j w ≤ 1 →
      pr (entries (bareLaw d m)) Bad ≤ G.η + G.charge j w

def Claim (G : Stage) (F : Type) [Field F] [Fintype F] (j m : ℕ) :=
  ∀ {n k : ℕ} {w : Fin n → ℝ} {d : Fin n → Dist (Cell F)},
    (∀ i, Good G.p (w i) (d i)) → G.Range w j →
    m+k=n → pr (entries (bareLaw d m)) Bad ≤ G.bound j w m k

theorem walk {w : Fin (n+3) → ℝ} {d : Fin (n+3) → Dist (Cell F)}
    (r : G.Ok) (odd : (2:F) ≠ 0) (ih : G.Claim F j m)
    (h : ∀ i, Good G.p (w i) (d i)) (z : G.Range w j) (a : Active G w)
    (e : m+1+k=n+3) (t : G.trend (size (Fin (n+3))) (k+1) ≤ 1)
    (u : G.load j w ≤ 1) :
    pr (entries (bareLaw d (m+1))) Bad ≤ G.bound j w (m+1) k := by
  obtain ⟨T,g⟩ := a.sample r fun i => (h i).tag
  have : Nonempty T := g.pos r
  obtain ⟨y,p,_⟩ := r.control z.start (by positivity) t
  have l : 3 ≤ k := by exact_mod_cast (show (3:ℝ) ≤ k by linarith [y.big])
  have b := mul_le_mul_of_nonneg_left (show size (Fin n) ≤ size (Fin (n+3)) by simp [size]) r.r.lp.le
  have c : size (Fin n) = size (Fin (n+3))-3 := by simp [size]
  have q : size (Fin (n+2)) = size (Fin (n+3))-1 := by simp [size];ring
  apply late_step r a g odd h e z.single u ⟨r.toPlateau,p,g.wide⟩ y t
  · intro f
    apply ih (good_fuse f h) _ (by omega)
    refine ⟨z.toFits.merge f,?_,?_,?_,?_⟩
    · rw [q];linarith only [z.start,r.r.lp]
    · rw [q];linarith only [a.thick,r.r.lp]
    · rw [reduce_mom]
      exact (sub_le_self _ (loss_mom_nn z.lower _ _ _)).trans z.few
    rw [single_merge z.lower]
    exact (sub_le_self _ (add_nonneg (ind_nonneg _) (ind_nonneg _))).trans z.single
  · exact ih h z (by omega)
  intro f
  apply ih (good_drop h f) _ (by omega)
  refine ⟨z.toFits.drop f,b.trans z.start,?_,?_,?_⟩
  · rw [c];linarith only [a.thick]
  · exact (drop_mono w f (fun x => (1/x)^4) (fun _ => by positivity)).trans z.few
  exact (drop_mono w f (fun x => ind (x=1)) (fun _ => ind_nonneg _)).trans z.single

theorem late (r : G.Ok) (odd : (2:F) ≠ 0) (exit : G.Exit F j) (m : ℕ) :
    Claim G F j m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n k w d h z e
    by_cases big : 1 ≤ G.bound j w m k
    · exact (pr_le _ _).trans big
    have t := mass_nn r.r z.toFits
    have q := r.load_nn j w
    have v := r.energy_nn w
    have g : 0 < G.trend (size (Fin n)) (k+1) := potential_pos _ _ _
    have u := mul_nonneg (Nat.cast_nonneg m) r.fee
    unfold bound amount charge at big ⊢
    have q1 : G.trend (size (Fin n)) (k+1) ≤ 1 := by linarith [r.slack]
    have q2 : G.charge j w ≤ 1 := by unfold charge;linarith [r.slack]
    by_cases low : G.D.l*size (Fin n) < G.ε
    · apply (exit h z low e q1 q2).trans
      unfold charge;linarith
    have cap : G.D.squareFee w ≤ cutoff G.D := by
      have b : energy G.D w ≤ 1 := by linarith [r.slack]
      rw [energy,div_le_iff₀ r.hp] at b
      linarith [r.hp]
    have a : Active G w := ⟨z.toFits,not_lt.mp low,z.few,cap,by linarith [r.slack]⟩
    have q3 : G.load j w ≤ 1 := by linarith [r.slack]
    cases m with
    | zero =>
      have o : pr (entries (bareLaw d 0)) Bad = 0 := by simp [pr,bad_empty]
      rw [o];linarith [r.slack]
    | succ m =>
      have y := (r.control z.start (by positivity) q1).1.big
      have l : 3 ≤ k := by exact_mod_cast (show (3:ℝ) ≤ k by linarith)
      obtain ⟨n,rfl⟩ : ∃ j, n=j+3 := ⟨n-3,by omega⟩
      exact walk r odd (ih m (Nat.lt_succ_self m)) h z a e q1 q3
