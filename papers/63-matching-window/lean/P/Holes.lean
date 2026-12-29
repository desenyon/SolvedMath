module
public import P.Refresh

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv
open scoped Classical
variable {F : Type} {n m : ℕ}

def closed (i : Fin m) (A : Arr (Cell F) n m) (j : Fin n) :=
  ∀ k, k ≠ i → (A k j).2=false

def fixed (i : Fin m) (A : Arr (Cell F) n m) := ∀ j, ¬closed i A j

def rescue (i : Fin m) (A : Arr (Cell F) n m) (y : V (Cell F) n) :=
  ∑ j, ind (closed i A j) * (1-ind ((y j).2=false))

theorem full_renew (i : Fin m) (A : Arr (Cell F) n m) (y : V (Cell F) n) :
    full (renew i A y) ↔ ∀ j, closed i A j → (y j).2 ≠ false := by
  constructor
  · intro h j c b
    apply h j
    intro k
    by_cases g : k=i
    · subst k; simp [tr,renew,b]
    simp only [tr,renew,update_of_ne g]
    exact c k g
  · intro h j b
    apply h j
    · intro k g
      simpa only [tr,renew,update_of_ne g] using b k
    simpa only [tr,renew,update_self] using b i

theorem fixed_empty (i : Fin m) (A : Arr (Cell F) n m) {y : V (Cell F) n}
    (h : empty y) : full (renew i A y) ↔ fixed i A := by
  rw [full_renew]
  exact ⟨fun f j g => f j g (h j),fun f j g => (f j g).elim⟩

theorem rescue_bounds (i : Fin m) (A : Arr (Cell F) n m) (y : V (Cell F) n) :
    0 ≤ ind (full (renew i A y))-ind (fixed i A) ∧
    ind (full (renew i A y))-ind (fixed i A) ≤ rescue i A y := by
  have a (j : Fin n) (_ : j ∈ univ) :
      0 ≤ ind (closed i A j) * (1-ind ((y j).2=false)) :=
    mul_nonneg (ind_nonneg _) (sub_nonneg.mpr (ind_le_one _))
  have r : 0 ≤ rescue i A y := sum_nonneg a
  by_cases f : fixed i A
  · have b : full (renew i A y) := (full_renew _ _ _).2 fun j c => (f j c).elim
    rw [yes f,yes b,sub_self]
    exact ⟨le_rfl,r⟩
  rw [no f,sub_zero]
  refine ⟨ind_nonneg _,?_⟩
  by_cases g : full (renew i A y)
  · unfold fixed at f
    push Not at f
    obtain ⟨j,c⟩ := f
    have e := single_le_sum a (mem_univ j)
    rw [yes c,no ((full_renew _ _ _).1 g j c),sub_zero,one_mul] at e
    exact (ind_le_one _).trans e
  rw [no g]
  exact r

variable [Fintype F]

theorem one_slot (d : Fin n → Dist (Cell F)) (j : Fin n) :
    avg (joint d) (fun y => ind ((y j).2=false)) = pr (d j) (fun x => x.2=false) := by
  rw [refresh d j]
  simp only [renew,update_self,avg_const,pr]

theorem closed_prob (d : Fin n → Dist (Cell F)) (i : Fin m) (j : Fin n) :
    pr (table d m) (fun A => closed i A j) = (pr (d j) (fun x => x.2=false))^(m-1) := by
  have e (A : Arr (Cell F) n m) :
      ind (closed i A j) = ∏ k ∈ univ.erase i, ind ((A k j).2=false) := by
    by_cases g : closed i A j
    · rw [yes g]
      exact (prod_eq_one fun k hk => yes (g k (mem_erase.mp hk).1)).symm
    rw [no g]
    unfold closed at g
    push Not at g
    obtain ⟨k,ne,u⟩ := g
    exact (prod_eq_zero (mem_erase.mpr ⟨ne,mem_univ k⟩) (no u)).symm
  simp only [pr,table,entries,e]
  rw [product_puncture (fun _ => joint d) i (fun y => ind ((y j).2=false))]
  simp only [one_slot,prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  rfl

theorem rescue_mean (d : Fin n → Dist (Cell F)) (i : Fin m) :
    avg (table d m) (fun A => avg (joint d) (rescue i A)) =
      ∑ j, (pr (d j) (fun x => x.2=false))^(m-1)*(1-pr (d j) (fun x => x.2=false)) := by
  unfold rescue
  simp only [avg_sum,avg_mul,avg_sub,avg_const,one_slot,avg_rmul]
  apply sum_congr rfl
  intro j _
  rw [← closed_prob d i j]; rfl
