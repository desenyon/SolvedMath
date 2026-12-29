module
public import P.Transition

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real Data
open scoped Classical
variable {n m k : ℕ} {F : Type} [Field F] [Fintype F] {D : Data}
  {p a b c : ℝ} {w : Fin (n+2) → ℝ} {d : Fin (n+2) → Dist (Cell F)}

def cost (D : Data) (n p : ℝ) (m : ℕ) :=
  4*(1-p)^m + 1/n + 2*noise D n

theorem first_cost (r : Ready D) (room : Room D (size (Fin (n+2))))
    (h : ∀ i, Good p (w i) (d i)) (v : 0 ≤ p) (u : p ≤ 1/2) (l : D.l = rate p)
    (odd : (2:F) ≠ 0) (g : Arc F D.c) (e : m+(k+1)=n+2) (low : (k+1:ℝ) ≤ D.K)
    (z : F) (t : k=0 ∨ z=0)
    (f : Fin (n+2) → Fin (n+2) → ℝ) (diag : ∀ i, 0 ≤ f i i)
    (pair : ∀ e : Perm (Fin (n+2)), Early (fuseLaw e d) m k (f (e (Fin.succ 0)) (e 0)))
    (more : Early d m (k+1) a)
    (step : (1-D.Bstep (size (Fin (n+2))) (k+1))*blend (flat _) f +
      D.Bstep (size (Fin (n+2))) (k+1)*a ≤ b) :
    |firstTerm d m k z| ≤ b*pr (table d m) full + cost D (size (Fin (n+2))) p m := by
  let N := size (Fin (n+2))
  have pos : 0 < N := size_pos _
  obtain ⟨o,q⟩ := B_range r room (by simp : 1 ≤ (k+1:ℝ))
  have non := le_trans (by positivity : 0 ≤ 16/N) o
  have c := all_pairs h v (by linarith) f diag pair
  have y := (le_abs_self _).trans (more 0 (Or.inr rfl))
  have j : 0 ≤ 4*(1-p)^m+1/N := by
    have : 0 < 1-p := by linarith
    positivity
  refine (first_step r room h v u l odd g e low z t).trans ?_
  unfold cost
  unfold N at j non
  linarith only [mul_le_mul_of_nonneg_left c (sub_nonneg.mpr q),
    mul_le_mul_of_nonneg_left y non,mul_nonneg non j,
    mul_le_mul_of_nonneg_right step (pr_nonneg (table d m) full)]

def toll (D : Data) (n M p : ℝ) (m : ℕ) (c : ℝ) :=
  cost D n p m + ((1-p)^m*(2*p)*M)^2 + n*((1-p)^m)^2 + c*((1-p)^m*(2*p)*M)

theorem account {w : Fin (n+1) → ℝ} {d : Fin (n+1) → Dist (Cell F)}
    (h : ∀ i, Good p (w i) (d i)) (v : 0 ≤ p) (u : p ≤ 1/2)
    (e : m+k=n) (z : F) (t : k=0 ∨ z=0)
    (base : |firstTerm d m k z| ≤ b*pr (table d m) full + cost D (size (Fin (n+1))) p m)
    (freshChild : ∀ i, Early (cut i d) m k (b+c)) (bp : 0 ≤ b) (cp : 0 ≤ c) :
    |avg (table d (m+1)) (score k z)| ≤
      b*pr (table d (m+1)) full + toll D (size (Fin (n+1))) (total w) p m c := by
  have a := rem d m k z
  have j := sum_le_sum (s:=univ) fun i _ => pay h i e z t (freshChild i)
  rw [← sum_mul] at j
  have q := (abs_sum_le_sum_abs _ _).trans j
  have y := (abs_add_le _ _).trans (add_le_add base q)
  have o := (abs_sub_abs_le_abs_sub _ _).trans a
  have g := (abs_nonneg _).trans a
  have s := (full_delta d m).trans (inc_total h m v u)
  have i : size (Fin (n+1)) = (n+1:ℝ) := by simp [size]
  have w1 := unused h m v u
  rw [← i] at w1
  unfold toll
  linarith only [o,y,w1,mul_nonneg bp g,mul_le_mul_of_nonneg_left s cp,mul_nonneg cp g]
