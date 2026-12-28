module
public import E.Contraction

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv Data Real
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {m n k : ℕ} {D : Data}
  {L : Laws F n m} {A C t : ℝ}

def Bound (L : Laws F n m) (a : ℝ) :=
  (m < n → pr (entries L) Bad ≤ a) ∧
  (∀ h : m=n, ∀ z : F, |pr (entries (h ▸ L : Laws F n n)) (fun X => pm X = z) -
    1/size F| ≤ a)

theorem Bound.bad (h : Bound L A) (e : m+k=n) :
    pr (entries L) Bad ≤ A + (if k=0 then 1/size F else 0) := by
  split
  · rename_i r
    subst k
    rw [Nat.add_zero] at e
    subst m
    have x := (abs_le.mp (h.2 rfl 0)).2
    exact (pr_mono _ (B:=fun X => pm X = 0) (fun X g => g id Function.injective_id)).trans
      (by linarith)
  rw [_root_.add_zero]
  exact h.1 (by omega)

theorem Bound.mono (h : Bound L A) (e : A ≤ C) : Bound L C :=
  ⟨fun t => (h.1 t).trans e,fun t z => (h.2 t z).trans e⟩

theorem trivial_bound (L : Laws F n m) (h : 1 ≤ A) : Bound L A := by
  refine ⟨fun _ => (pr_le _ _).trans h,?_⟩
  intro t z
  subst m
  have q : 1 ≤ size F := by unfold size; exact_mod_cast Fintype.card_pos (α:=F)
  have x : 1/size F ≤ 1 := by rw [div_le_iff₀ (size_pos _)]; linarith
  have y := one_div_pos.mpr (size_pos F)
  exact abs_le.mpr ⟨by linarith [pr_nonneg (entries L) (fun X => pm X = z)],
    by linarith [pr_le (entries L) (fun X => pm X = z)]⟩

theorem avg_abs {X : Type} [Fintype X] (p : Dist X) (f : X → ℝ) :
    |avg p f| ≤ avg p (fun x => |f x|) := by
  unfold avg
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun x _ => by rw [abs_mul,abs_of_nonneg (p.pos _)]

namespace Data

def stay (D : Data) (k : ℕ) :=
  if (k:ℝ)+1 ≤ D.K then 1-D.c*D.l*(k+1:ℝ) else keep D.l D.e k

def adv (D : Data) (n : ℝ) (k : ℕ) := (1-D.mist n)*(1-D.stay k)
def fee (D : Data) (n : ℝ) (k : ℕ) := if (k:ℝ)+1 ≤ D.K then 1/n else 0

def step (D : Data) (n : ℝ) (k : ℕ) (A C T t : ℝ) :=
  (1-D.adv n k)*A + D.adv n k*C + D.fee n k +
  t*(1/(D.e^2*D.B)) + D.o*(t*D.B+2*D.B/D.N) + D.u/D.N +
  16/n*T + 48/n^2 + 1/D.N^2

theorem Ready.short (r : Ready D) (h : (k:ℝ)+1 ≤ D.K) :
    2*D.l*(k+1:ℝ) ≤ 1 :=
  (mul_le_mul_of_nonneg_left h (by have := r.lp; positivity)).trans r.lu

theorem stay_nn (r : Ready D) (k : ℕ) : 0 ≤ D.stay k := by
  rw [stay]
  split
  · rename_i h
    have z := r.short h
    have p := r.lp
    linarith only [mul_le_mul_of_nonneg_right r.cu (show 0 ≤ D.l*(k+1:ℝ) by positivity),z]
  exact (exp_pos _).le

theorem stay_le (r : Ready D) (k : ℕ) : D.stay k ≤ 1 := by
  rw [stay]
  split
  · have p := r.lp
    have a := r.cp
    exact sub_le_self _ (by positivity)
  exact keep_le r.lp _ _

theorem mist_pos (D : Data) (n : ℝ) : 0 ≤ D.mist n := (exp_pos _).le
theorem mist_cap (r : Ready D) {n : ℝ} (a : 0 ≤ n) : D.mist n ≤ 1 :=
  faded_le (by linarith [r.eu]) (mul_nonneg (mul_pos r.lp r.ep).le a)

theorem adv_nn (r : Ready D) {n : ℝ} (a : 0 ≤ n) (k : ℕ) : 0 ≤ D.adv n k :=
  mul_nonneg (sub_nonneg.mpr (mist_cap r a)) (sub_nonneg.mpr (stay_le r k))

theorem adv_le (r : Ready D) {n : ℝ} (_a : 0 ≤ n) (k : ℕ) : D.adv n k ≤ 1 :=
  (mul_le_of_le_one_left (sub_nonneg.mpr (stay_le r k)) (sub_le_self 1 (mist_pos _ _))).trans
    (sub_le_self _ (stay_nn r k))

theorem fuse (r : Ready D) {n f x y v z T H : ℝ} (np : 0 < n) (ht : 0 ≤ t)
    (hf : D.mist n ≤ D.o) (eq : D.mist n = f) (k : ℕ)
    (ax : x ≤ A + t * (1/(D.e^2*D.B)) + D.fee n k)
    (ay : y ≤ A + t*D.B + 2*D.B/D.N) (az : z ≤ C)
    (ah : H ≤ 16/n*T + 48/n^2 + 1/D.N^2)
    (u : v ≤ (1-f)*D.stay k*x + f*y + (1-f)*(1-D.stay k)*z + D.u/D.N + H) :
    v ≤ D.step n k A C T t := by
  subst f
  have a := mist_pos D n
  have b := mist_cap r np.le
  have j := mul_nonneg (sub_nonneg.mpr b) (stay_nn r k)
  have low := r.Bp
  have high := r.Np
  have t₁ : 0 ≤ D.fee n k := by rw [fee];split <;> positivity
  have t₂ : 0 ≤ t * (1/(D.e^2*D.B)) := by positivity
  have i := (mul_le_of_le_one_left (stay_nn r k) (sub_le_self 1 a)).trans (stay_le r k)
  have av := adv_nn r np.le k
  unfold adv at av
  unfold step adv
  linarith only [u,ah,mul_le_mul_of_nonneg_left ax j,mul_le_mul_of_nonneg_left ay a,
    mul_le_mul_of_nonneg_left az av,
    mul_le_mul_of_nonneg_right i (add_nonneg t₂ t₁),
    mul_le_mul_of_nonneg_right hf (show 0 ≤ t*D.B+2*D.B/D.N by positivity)]
