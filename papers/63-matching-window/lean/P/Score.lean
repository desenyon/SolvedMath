module
public import P.Slice

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {n m k : ℕ} {z : F}

def rho (F : Type) [Fintype F] (k : ℕ) := if k=0 then 1/size F else 0
def score (k : ℕ) (z : F) (A : Arr (Cell F) n m) :=
  ind (cover A) * (ind (target (value A) z) - rho F k)

def Early (d : Fin n → Dist (Cell F)) (m k : ℕ) (b : ℝ) :=
  ∀ z : F, (k=0 ∨ z=0) →
    |avg (table d m) (score k z)| ≤ b * pr (table d m) full

theorem scored (d : Fin n → Dist (Cell F)) {b : ℝ} (h : Early d n 0 b) (z : F) :
    |bias d z| ≤ b * pr (table d n) full := by
  have t : testSq z = (score 0 z : Arr (Cell F) n n → ℝ) := by
    funext A
    simp [score,testSq,target_sq,rho]
  rw [bias,t]
  exact h _ (Or.inl rfl)

theorem rho_range (F : Type) [Field F] [Fintype F] (k : ℕ) :
    0 ≤ rho F k ∧ rho F k ≤ 1 := by
  have e : 1 ≤ size F := by unfold size;exact_mod_cast Fintype.card_pos (α:=F)
  rw [rho];split
  · exact ⟨one_div_pos.mpr (size_pos F) |>.le,div_le_self zero_le_one e⟩
  exact ⟨le_rfl,zero_le_one⟩

theorem dev_le (A : Arr F n m) (k : ℕ) (z : F) :
    |ind (target A z)-rho F k| ≤ 1 := by
  obtain ⟨a,b⟩ := rho_range F k
  exact abs_le.mpr ⟨by linarith [ind_nonneg (target A z)],by linarith [ind_le_one (target A z)]⟩

theorem score_le (A : Arr (Cell F) n m) (k : ℕ) (z : F) :
    |score k z A| ≤ ind (full A) := by
  rw [score,abs_mul,abs_of_nonneg (ind_nonneg _)]
  exact (mul_le_of_le_one_right (ind_nonneg _) (dev_le _ _ _)).trans
    (ind_mono fun h => h.2)

theorem early_unit (d : Fin n → Dist (Cell F)) {b : ℝ} (h : 1 ≤ b) :
    Early d m k b := by
  intro z _
  calc
    _ ≤ _ := avg_abs _ _
    _ ≤ pr (table d m) full := avg_le _ fun A => score_le _ _ _
    _ ≤ _ := le_mul_of_one_le_left (pr_nonneg _ _) h

omit [Field F] [Fintype F] in
theorem val_add (y : V (Cell F) n) (A : Arr (Cell F) n m) :
    value (add y A) = add (fun i => (y i).1) (value A) := by
  funext j i
  cases j using Fin.cases <;> simp [value]

omit [Field F] [Fintype F] in
theorem safe_cover (y : V (Cell F) (n+1)) (A : Arr (Cell F) (n+1) m)
    (i : Fin (n+1)) (x : empty (tr A i)) (a : (y i).2=true)
    (b : full (eraseRow i A)) : cover (add y A) ↔ cover (eraseRow i A) := by
  have l : ¬ empty y := fun h => by have e := h i; simp [a] at e
  have u : full (add y A) := by
    intro j t
    by_cases e : j=i
    · subst j; have g := t 0; simp [tr,a] at g
    apply full_eraseRow.mp b j e
    intro k
    simpa only [tr,add_succ] using t k.succ
  simp [cover,u,b,live_add,l,live_eraseRow x]

theorem forced_score (y : V (Cell F) (n+1)) (A : Arr (Cell F) (n+1) m)
    (i : Fin (n+1)) (h : empty (tr A i)) (a : (y i).2=true) (u : (y i).1 ≠ 0)
    (b : full (eraseRow i A)) (zero : ∀ j, value A j i = 0)
    (e : m+k=n) (z : F) :
    score k z (add y A) ≤ score k (z/(y i).1) (eraseRow i A) ∧
      (k=0 → score k z (add y A) = score k (z/(y i).1) (eraseRow i A)) := by
  have r : value (eraseRow i A) = eraseRow i (value A) := rfl
  rw [score,score,safe_cover y A i h a b,val_add,r]
  by_cases t : k=0
  · subst k
    rw [Nat.add_zero] at e
    subst n
    rw [forced_square _ _ i zero u]
    simp
  rw [rho,ite_eq_right t,sub_zero,sub_zero]
  exact ⟨mul_le_mul_of_nonneg_left (ind_mono (forced_target _ _ i zero u _)) (ind_nonneg _),
    fun g => (t g).elim⟩
