module
public import E.Recursive

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv
open scoped Classical
variable {F : Type} [Field F] {m n : ℕ}

theorem square_bad (A : Arr F n n) : Bad A ↔ pm A = 0 := by
  refine ⟨fun g => g id Function.injective_id,fun h r hr => ?_⟩
  exact (pm_rows A (Equiv.ofBijective r (Finite.injective_iff_bijective.mp hr))).trans h

theorem fill (A : Arr F (n+1) n) :
    (∀ x, pm (add x A) = 0) ↔ Bad A := by
  refine ⟨?_,fun b x => (square_bad _).mp (b.cons x)⟩
  intro h r hr
  obtain ⟨s,g⟩ := Perm.exists_extending_pair Fin.succ r (Fin.succ_injective _) hr
  let x : V F (n+1) := fun j => if j = s 0 then 1 else 0
  have e := (pm_rows (add x A) s).trans (h x)
  rw [laplace,sum_eq_single_of_mem 0 (mem_univ _) (fun j _ hj => by simp [x,hj])] at e
  unfold cut at e
  simpa [minor,x,g] using e

theorem linear_pm (A : Arr F (n+1) n) (x y : V F (n+1)) (a : F) :
    pm (add (x + a • y) A) = pm (add x A) + a * pm (add y A) := by
  simp only [laplace (add _ A),add_succ,add_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    add_mul,mul_assoc,sum_add_distrib,mul_sum]

variable [Fintype F]

def score (x : F) := (size F * ind (x=0) - 1) / (size F-1)

theorem score_zero (F : Type) [Field F] [Fintype F] : score (0:F)=1 := by
  rw [score,yes rfl,mul_one,div_self (by linarith [size_ge F])]

theorem score_le (x : F) : score x ≤ 1 := by
  have a : 0 < size F-1 := by linarith [size_ge F]
  rw [score,div_le_iff₀ a,one_mul]
  linarith [mul_le_mul_of_nonneg_left (ind_le_one (x=0)) (size_pos F).le]

theorem score_avg {X : Type} [Fintype X] [Nonempty X] (f : X → F) :
    av (fun x => score (f x)) =
    (size F * av (fun x => ind (f x=0)) - 1)/(size F-1) := by
  simp only [score,av_div,av_sub,av_mul,av_const]

theorem score_smul (x a : F) (ha : a ≠ 0) : score (a*x) = score x := by
  simp [score,ha]

theorem score_line (b c : F) (hc : c ≠ 0) : av (fun a => score (b+a*c)) = 0 := by
  have h : av (fun a : F => score a) = 0 := by
    rw [score_avg,av_one, mul_one_div_cancel (size_pos _).ne',sub_self,zero_div]
  exact (av_via ((Equiv.mulRight₀ c hc).trans (Equiv.addLeft b)) score).symm.trans h

theorem score_linear (L : V F n → F)
    (h : ∀ x y a, L (x+a • y) = L x + a * L y) (b : F) :
    av (fun x => score (b+L x)) = ind (∀ x, L x=0) * score b := by
  by_cases g : ∀ x, L x=0
  · rw [yes g,one_mul]
    simp only [g,_root_.add_zero,av_const]
  obtain ⟨y,hy⟩ := not_forall.mp g
  rw [no g,zero_mul]
  have e (a : F) : av (fun x => score (b+L x)) =
      av (fun x => score (b + L (x + a • y))) := av_via (Equiv.addRight (a • y)) _
  rw [← av_const (X:=F) (av (fun x => score (b+L x))),av_eq e,av_swap,← av_const (X:=V F n) 0]
  apply av_eq
  intro x
  simp only [h,← add_assoc]
  exact score_line _ _ hy

theorem score_column (A : Arr F (n+1) n) :
    av (fun x => score (pm (add x A))) = ind (Bad A) := by
  have e := score_linear (fun x => pm (add x A)) (linear_pm A) 0
  simpa only [zero_add,fill,score_zero,mul_one] using e

theorem score_square (F : Type) [Field F] [Fintype F] (n : ℕ) :
    av (fun A : Arr F (n+1) (n+1) => score (pm A)) = beta F (n+1) n := by
  rw [av_cons,av_swap]
  exact av_eq score_column
