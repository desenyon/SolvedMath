module
public import P.Mixture

@[expose] public section
noncomputable section
namespace Expo.Poisson
open Finset Function Equiv
open scoped Classical
variable {n m : ℕ} {F : Type} [Field F]

def target (A : Arr F n m) (z : F) :=
  ∀ r : Fin m → Fin n, Injective r → minor A r = z

theorem target_sq (A : Arr F n n) (z : F) :
    target A z ↔ pm A = z := by
  refine ⟨fun g => g id injective_id,fun h r t => ?_⟩
  exact (pm_rows A (Equiv.ofBijective r (Finite.injective_iff_bijective.mp t))).trans h

def eraseRow {X : Type} (i : Fin (n+1)) (A : Arr X (n+1) m) : Arr X n m :=
  fun j => cut i (A j)

theorem unit_expansion (A : Arr F (n+1) m) (y : V F (n+1))
    (i : Fin (n+1)) (h : ∀ j, A j i = 0) (r : Fin m → Fin n) :
    minor (add y A) (add i (skipAt i ∘ r)) = y i * minor (eraseRow i A) r := by
  rw [minor_tr_add]
  rw [laplace,Fin.sum_univ_succ]
  have a (j : Fin m) : tr (add y A) i j.succ = 0 := by simp [tr,h]
  simp only [a,zero_mul,sum_const_zero,_root_.add_zero,add_zero,add_succ]
  rw [← pm_tr]
  congr 1

theorem forced_target (A : Arr F (n+1) m) (y : V F (n+1))
    (i : Fin (n+1)) (h : ∀ j, A j i = 0) (u : y i ≠ 0) (z : F)
    (a : target (add y A) z) : target (eraseRow i A) (z/y i) := by
  intro r hr
  have b := a (add i (skipAt i ∘ r))
    (add_inj ((skipAt_inj i).comp hr) fun j => (skipAt_ne i (r j)).symm)
  rw [unit_expansion A y i h] at b
  exact (eq_div_iff u).mpr ((mul_comm _ _).trans b)

theorem forced_square (A : Arr F (n+1) n) (y : V F (n+1))
    (i : Fin (n+1)) (h : ∀ j, A j i = 0) (u : y i ≠ 0) (z : F) :
    target (add y A) z ↔ target (eraseRow i A) (z/y i) := by
  refine ⟨forced_target A y i h u z,fun a => ?_⟩
  have g := unit_expansion A y i h id
  rw [a id injective_id,mul_div_cancel₀ _ u] at g
  have e := (target_sq (add y A) _).2 rfl (add i (skipAt i ∘ id))
    (add_inj (skipAt_inj i) (fun j => (skipAt_ne i j).symm))
  exact (target_sq _ _).2 (e.symm.trans g)
