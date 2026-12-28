module
public import E.Square

@[expose] public section
noncomputable section
namespace Expo
open Finset Function
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {M : Mix F} {m k n : ℕ}

def Bal (M : Mix F) (m : ℕ) (a : ℝ) := ∀ L : Laws F m m, Valid M L → ∀ z,
  |pr (entries L) (fun A => pm A = z) - 1/size F| ≤ a

def RangeCost (M : Mix F) (k m : ℕ) (a : ℝ) :=
  if k = 0 then Bal M m a else Bound M k m a

theorem Bal.bound {a : ℝ} (h : Bal M m a) : Bound M 0 m (a+1/size F) := by
  intro n e L g
  simp only [Nat.add_zero] at e
  subst n
  have w := (abs_le.mp (h L g 0)).2
  exact (pr_mono (entries L) (B:=fun A => pm A = 0) (fun A ha => ha id injective_id)).trans
    (by linarith)

theorem basic (M : Mix F) (k m : ℕ) {a : ℝ} (h : 1 ≤ a) : RangeCost M k m a := by
  unfold RangeCost
  split
  · intro L _ z
    have r : 1 ≤ size F := by unfold size; exact_mod_cast Fintype.card_pos (α:=F)
    have x : 1/size F ≤ 1 := by rw [div_le_iff₀ (size_pos _)]; linarith
    have y := one_div_pos.mpr (size_pos F)
    exact abs_le.mpr ⟨by linarith [pr_nonneg (entries L) (fun A => pm A = z)],
      by linarith [pr_le (entries L) (fun A => pm A = z)]⟩
  exact fun _ _ _ => (pr_le _ _).trans h

def step (t : ℝ) (k : ℕ) (n a b : ℝ) :=
  (1-gap t k)*a + gap t k*b + 1/n + remErr t n

omit [Field F] [Fintype F] in
theorem close_step (M : Mix F) (k : ℕ) {n a b c u v w : ℝ} (hn : 0 < n)
    (x : v ≤ n + n^2*(a+c)) (y : w ≤ b)
    (z : n^2*u ≤ (1-gap M.t k)*(v - n^2*c) + gap M.t k*(n^2*w) + n^2*remErr M.t n) :
    u ≤ step M.t k n a b := by
  have p := (gap_pos M k).le
  have q := sub_nonneg.mpr (gap_le M k)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
  have l : n^2 * (1/n) = n := by field_simp
  unfold step
  rw [mul_add,mul_add,l]
  linarith only [z,mul_le_mul_of_nonneg_left x q,
    mul_le_mul_of_nonneg_left y (mul_nonneg p (sq_nonneg n)),mul_nonneg p hn.le]

theorem step_rect (odd : (2:F) ≠ 0) {a b : ℝ} (ha : 0 ≤ a)
    (h : Bound M k m a) (g : Bound M (k+1) m b)
    (hk : k ≠ 0) (e : m+1+k=n+2) (hl : 16 ≤ M.t*((n+2:ℕ):ℝ)) :
    Bound M k (m+1) (step M.t k ((n+2:ℕ):ℝ) a b) := by
  intro l d L hL
  rw [e] at d
  subst l
  have x := hits_bound ha (by omega : m+k=n+1) h (rest L) (rest_valid hL)
  have y := g (by omega : m+(k+1)=n+2) (rest L) (rest_valid hL)
  rw [pr,split_entries]
  apply close_step M k (c:=0) (v:=avg (entries (rest L)) (fun A => hits (feat A))) (by positivity) (by simpa only [_root_.add_zero] using x) y
  have z := avg_le (entries (rest L)) (fun A => rect_cost M odd A (L 0) (hL 0)
    (by omega : m+(k+1)=n+2) hl)
  simp only [avg_mul,avg_add,avg_const] at z
  simp only [gap,hk,↓reduceIte,mul_zero,sub_zero]
  exact z

theorem avg_abs {X : Type} [Fintype X] (p : Dist X) (f : X → ℝ) :
    |avg p f| ≤ avg p (fun x => |f x|) := by
  unfold avg
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => by
    rw [abs_mul,abs_of_nonneg (p.pos x)])

theorem step_square {a b : ℝ} (ha : 0 ≤ a) (h : Bal M (n+1) a)
    (g : Bound M 1 (n+1) b) (hl : 16 ≤ M.t*((n+2:ℕ):ℝ)) :
    Bal M (n+2) (step M.t 0 ((n+2:ℕ):ℝ) a b) := by
  intro L hL z
  let P := entries (rest L)
  let f (A : Arr F (n+2) (n+1)) := pr (joint (L 0)) (fun y => pm (add y A) = z)
  have x := hits_bound (add_nonneg ha (one_div_pos.mpr (size_pos F)).le)
    (Nat.add_zero (n+1)) h.bound (rest L) (rest_valid hL)
  have y := g rfl (rest L) (rest_valid hL)
  have eq : pr (entries L) (fun A => pm A = z) = avg P f := split_entries L _
  rw [eq,← avg_const P (1/size F),← avg_sub]
  refine (avg_abs P _).trans (close_step M 0 (by positivity) x y ?_)
  have w := avg_le P (fun A => square_cost M A (L 0) (hL 0) z hl)
  simp only [avg_mul,avg_add,avg_sub,avg_const] at w
  rw [← div_eq_mul_one_div (((n+2:ℕ):ℝ)^2) (size F)]
  exact w
