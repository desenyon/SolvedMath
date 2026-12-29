module
public import P.Cov

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real
open scoped Classical
variable {F : Type} [Fintype F] {n m : ℕ} {p : ℝ}

def cover (A : Arr (Cell F) n m) := live A ∧ full A

theorem cov (d : Fin n → Dist (Cell F)) (m : ℕ) :
    |pr (table d m) cover - (1-pr (joint d) empty)^m * pr (table d m) full| ≤
      m * price d m := by
  have e : test univ = fun A : Arr (Cell F) n m => ind (cover A) := by
    funext A
    have u : partialLive univ A ↔ live A := by simp [partialLive,live]
    unfold test cover
    rw [u]
    by_cases h : live A <;> simp [h,ind]
  simpa only [pr,e,card_univ,Fintype.card_fin] using cov_many (univ : Finset (Fin m)) d

theorem square_sym (v : Dist (Cell F)) (n : ℕ) :
    pr (table (fun _ : Fin n => v) n) full = pr (table (fun _ : Fin n => v) n) live :=
  transpose_avg (fun _ _ => v) (fun A => ind (live A))

variable [Field F]

theorem seed_cov (F : Type) [Field F] [Fintype F] (n : ℕ)
    (h : 0 ≤ p) (u : p ≤ 1) (s : p ≤ 1/2) :
    |pr (table (fun _ : Fin n => seed F h u) n) cover -
      (1-(1-p)^n)^n * (1-(1-p)^n)^n| ≤
      n * ((1-p)^n * (n * ((1-p)^(n-1) * p))) := by
  let d := fun _ : Fin n => seed F h u
  have a := fun _ : Fin n => good_seed F h u s
  have z : blank p (total (fun _ : Fin n => (1:ℝ))) = (1-p)^n := by
    have e : (1-p)^n = (blank p 1)^n := by rw [blank_one (by linarith)]
    rw [e]
    simp only [total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,blank,
      ← exp_nat_mul]
    congr 1;ring
  have t : pr (seed F h u) (fun x => x.2=false) = 1-p :=
    (good_seed F h u s).none.trans (blank_one (by linarith))
  have b := cov d n
  simp only [d,square_sym,live_prob a n,price,empty_prob a,z,t,sub_sub_cancel,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul] at b
  exact b
