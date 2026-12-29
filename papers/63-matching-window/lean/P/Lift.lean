module
public import P.Rescue

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {n m k : ℕ} {p a : ℝ}
  {d : Fin (n+1) → Dist (Cell F)} {w : Fin (n+1) → ℝ}
variable {X Y : Type} [Fintype X] [Fintype Y]

def mean (l : Dist X) (r : Dist Y) (f : X → Y → ℝ) := avg l fun x => avg r (f x)

theorem mean_abs (l : Dist X) (r : Dist Y) (f : X → Y → ℝ) :
    |mean l r f| ≤ mean l r (fun x y => |f x y|) :=
  (avg_abs _ _).trans (avg_le _ fun _ => avg_abs _ _)

theorem mean_add (l : Dist X) (r : Dist Y) (f g : X → Y → ℝ) :
    mean l r (fun x y => f x y+g x y) = mean l r f+mean l r g := by
  unfold mean
  simp only [avg_add]

theorem mean_sub (l : Dist X) (r : Dist Y) (f g : X → Y → ℝ) :
    mean l r (fun x y => f x y-g x y) = mean l r f-mean l r g := by
  unfold mean
  simp only [avg_sub]

theorem mean_sum {I : Type} [Fintype I] (l : Dist X) (r : Dist Y) (f : X → Y → I → ℝ) :
    mean l r (fun x y => ∑ i, f x y i) = ∑ i, mean l r (fun x y => f x y i) := by
  unfold mean
  simp only [avg_sum]

def ticket (d : Fin (n+1) → Dist (Cell F)) (m : ℕ) (i : Fin (n+1)) :=
  pr (d i) clean * pr (table d m) (alone i)

theorem fresh_prob (d : Fin (n+1) → Dist (Cell F)) (m : ℕ) (i : Fin (n+1)) :
    mean (table d m) (joint d) (fun A y => ind (fresh i A y)) = ticket d m i := by
  simp only [mean,fresh,ind_and,avg_mul,avg_rmul]
  rw [refresh d i]
  simp only [renew,update_self,avg_const]
  exact mul_comm _ _

theorem pay (h : ∀ i, Good p (w i) (d i)) (i : Fin (n+1))
    (e : m+k=n) (z : F) (r : k=0 ∨ z=0) (b : Early (cut i d) m k a) :
    |mean (table d m) (joint d) (fun A y => ind (fresh i A y)*score k z (add y A))| ≤
      ticket d m i * a := by
  rw [← fresh_prob,mean,mean,avg_comm,avg_comm (table d m) (joint d)
    (fun A y => ind (fresh i A y)),← avg_rmul]
  apply (avg_abs _ _).trans
  apply avg_le
  intro y
  by_cases g : clean (y i)
  · simp only [fresh,g,and_true]
    rw [mul_comm _ a]
    exact rescue_bound h i e z r b y g
  simp [fresh,g,ind]

def firstTerm (d : Fin n → Dist (Cell F)) (m k : ℕ) (z : F) :=
  mean (table d m) (joint d) (fun A y => ind (full A)*score k z (add y A))

theorem rem (d : Fin (n+1) → Dist (Cell F)) (m k : ℕ) (z : F) :
    |avg (table d (m+1)) (score k z) - (firstTerm d m k z +
      ∑ i, mean (table d m) (joint d) (fun A y => ind (fresh i A y)*score k z (add y A)))| ≤
    pr (table d (m+1)) full - (pr (table d m) full + ∑ i, ticket d m i) := by
  have e := (mean_abs (table d m) (joint d) (fun A y =>
    score k z (add y A) - (ind (full A)*score k z (add y A) +
      ∑ i, ind (fresh i A y)*score k z (add y A)))).trans
      (show _ ≤ mean (table d m) (joint d) (fun A y =>
        ind (full (add y A)) - success A y) from
        avg_le _ fun A => avg_le _ fun y => separate_score A y k z)
  simp only [success,mean_sub,mean_add,mean_sum,fresh_prob] at e
  rw [table_split,pr,table_split,pr]
  unfold mean at e
  simp only [avg_const] at e
  exact e
