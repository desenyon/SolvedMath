module
public import P.Initial

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv Real Data
open scoped Classical
variable {n m : ℕ} {F : Type} [Field F] {A : Arr (Cell F) (n+1) m}

def vacancies (A : Arr (Cell F) n m) := ∑ i, ind (empty (tr A i))
def category (j : ℕ) (A : Arr (Cell F) n m) := clear A ∧ vacancies A = j

omit [Field F] in
theorem vacancies_cut (i : Fin (n+1)) (A : Arr (Cell F) (n+1) m) :
    vacancies (eraseRow i A) = vacancies A - ind (empty (tr A i)) :=
  cut_sum i (fun j => ind (empty (tr A j)))

omit [Field F] in
theorem no_vacancies (A : Arr (Cell F) n m) : vacancies A = 0 ↔ full A := by
  refine ⟨fun e i h => ?_,fun a => sum_eq_zero fun i _ => no (a i)⟩
  have w : ind (empty (tr A i)) ≤ vacancies A :=
    single_le_sum (f:=fun j => ind (empty (tr A j))) (fun _ _ => ind_nonneg _) (mem_univ _)
  linarith only [w,e,yes h]

theorem strip_bad (i : Fin (n+1)) (g : ∀ j, value A j i = 0)
    (b : Bad (value (eraseRow i A))) : Bad (value A) := by
  intro f inj
  by_cases a : ∃ j, f j=i
  · obtain ⟨j,t⟩ := a
    let B : Arr F m m := fun k l => value A k (f l)
    change pm B = 0
    rw [← pm_tr,pm,Matrix.permanent]
    apply sum_eq_zero
    intro σ _
    exact prod_eq_zero (mem_univ (σ.symm j)) (by simp [tr,B,t,g])
  push Not at a
  choose r hr using fun j => (slot_or_cut i (f j)).resolve_left (a j)
  have k : Injective r := by
    intro x y h
    apply inj
    rw [← hr x,← hr y,h]
  have v : f = skipAt i ∘ r := funext fun j => (hr j).symm
  rw [v]
  exact b r k

theorem category_up (i : Fin (n+1)) (j : ℕ) (e : empty (tr A i))
    (g : ∀ k, value A k i = 0) (b : category j (eraseRow i A)) :
    category (j+1) A := by
  refine ⟨⟨(live_eraseRow e).mpr b.1.1,strip_bad i g b.1.2⟩,?_⟩
  have t := b.2
  rw [vacancies_cut,yes e] at t
  push_cast;linarith

theorem cut_same {X : Type} (x : X) (d : Fin n → X)
    (i : Fin (n+1)) (h : add x d i = x) : cut i (add x d) = d := by
  funext j
  rw [cut,skipAt,swap_apply_def]
  split_ifs with u v
  · exact (Fin.succ_ne_zero j u).elim
  · subst i
    simpa using h.symm
  simp
