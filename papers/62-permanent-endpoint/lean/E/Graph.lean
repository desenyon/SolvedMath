module
public import E.Lower

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Equiv
open scoped Classical

abbrev Graph (n : ℕ) := Arr Bool n n
variable {n : ℕ} {F : Type} [Field F] [Fintype F]

def adjacency (F : Type) [Field F] (A : Graph n) : Arr F n n :=
  fun i j => if A i j then 1 else 0

def weight (p : ℝ) (A : Graph n) := ∏ i, ∏ j, if A i j then p else 1-p

def matchCount (A : Graph n) :=
  (univ.filter (fun σ : Perm (Fin n) => ∀ i, A (σ i) i = true)).card

omit [Fintype F] in
theorem graph_pm (A : Graph n) : pm (adjacency F A) = (matchCount A : F) := by
  rw [pm,Matrix.permanent,matchCount,← sum_boole]
  apply sum_congr rfl
  intro σ _
  by_cases h : ∀ i, A (σ i) i = true
  · simp [adjacency,h]
  simp only [h,↓reduceIte]
  push Not at h
  obtain ⟨i,t⟩ := h
  exact prod_eq_zero (mem_univ i) (by simp [adjacency,t])

omit [Fintype F] in
theorem graph_inj : Injective (adjacency (n:=n) F) := by
  intro A B h
  funext i j
  have w := congrFun (congrFun h i) j
  by_cases g : A i j = true <;> by_cases l : B i j = true <;>
    simp_all [adjacency]

variable {p : ℝ} (h : 0 ≤ p) (u : p ≤ 1)
def graphLaw (F : Type) [Field F] [Fintype F] (n : ℕ) (h : 0 ≤ p) (u : p ≤ 1) :
    Laws F n n := fun _ _ => coin F p h u

theorem graph_avg (f : Arr F n n → ℝ) :
    ∑ A : Graph n, weight p A * f (adjacency F A) = avg (entries (graphLaw F n h u)) f := by
  apply Fintype.sum_of_injective (adjacency F) graph_inj
  · intro A ne
    have ex : ∃ i j, A i j ≠ 1 ∧ A i j ≠ 0 := by
      by_contra! w
      apply ne
      refine ⟨fun i j => decide (A i j = 1),?_⟩
      funext i j
      by_cases e : A i j = 1
      · simp [adjacency,e]
      simp [adjacency,w i j e]
    obtain ⟨i,j,a,b⟩ := ex
    apply mul_eq_zero_of_left
    simp only [entries,joint,graphLaw]
    apply prod_eq_zero (mem_univ i)
    exact prod_eq_zero (mem_univ j) (by simp [coin,a,b])
  intro A
  congr 1
  unfold weight entries
  simp only [joint,graphLaw]
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro j _
  cases r : A i j <;> simp [coin,adjacency,r]

def law (F : Type) [Field F] (n : ℕ) (p : ℝ) (z : F) :=
  ∑ A : Graph n, weight p A * ind ((matchCount A : F) = z)

theorem graph_law (z : F) :
    law F n p z = pr (entries (graphLaw F n h u)) (fun A => pm A = z) := by
  rw [pr,← graph_avg]
  simp only [graph_pm,law]
