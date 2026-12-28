module
public import E.Erase
public import Mathlib.Data.Finset.Powerset

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv
open scoped Classical
variable {F : Type} [Field F] {n : ℕ}

def thin (u : V F n) := #(univ.filter (fun i => u i ≠ 0)) ≤ 2

theorem triple_places (u : V F (n+3)) (h : ¬thin u) :
    ∃ e : Perm (Fin (n+3)), u (e 0) ≠ 0 ∧ u (e (Fin.succ 0)) ≠ 0 ∧
      u (e (Fin.succ (Fin.succ 0))) ≠ 0 := by
  let s := univ.filter (fun i => u i ≠ 0)
  have a : Fintype.card (Fin 3) ≤ Fintype.card s := by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact lt_of_not_ge h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le a
  obtain ⟨e,g⟩ := Perm.exists_extending_pair (Fin.castLE (by omega : 3 ≤ n+3))
    (fun i => (f i).val) (Fin.castLE_injective _) (Subtype.val_injective.comp f.injective)
  have l (i) : u (e (Fin.castLE (by omega : 3 ≤ n+3) i)) ≠ 0 := by
    rw [g]
    exact (mem_filter.mp (f i).property).2
  exact ⟨e,l 0,l (Fin.succ 0),l (Fin.succ (Fin.succ 0))⟩

def rep (p : (Fin 2 → Fin n) × (Fin 2 → F)) (i : Fin n) :=
  ∑ j, if p.1 j = i then p.2 j else 0

theorem rep_onto (hn : 2≤n) (u : V F n) (h : thin u) :
    ∃ p : (Fin 2 → Fin n) × (Fin 2 → F), rep p = u := by
  obtain ⟨s,g,t⟩ := Finset.exists_superset_card_eq h (by simpa using hn)
  let e := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,t] : Fintype.card s = 2)).symm
  refine ⟨(fun j => (e j).val,fun j => u (e j).val),?_⟩
  funext i
  by_cases b : i ∈ s
  · let j := e.symm ⟨i,b⟩
    have hj : e j = ⟨i,b⟩ := e.apply_symm_apply _
    unfold rep
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · simp [hj]
    intro l _ r
    have a : (e l).val ≠ i := fun a => r (e.injective (by rw [hj]; exact Subtype.ext a))
    simp [a]
  have a : u i = 0 := by by_contra c;exact b (g (mem_filter.mpr ⟨mem_univ _,c⟩))
  rw [a]
  apply sum_eq_zero
  intro j _
  have z : (e j).val ≠ i := fun c => b (c ▸ (e j).property)
  simp [z]

variable [Fintype F]

theorem sparse_bound (F : Type) [Field F] [Fintype F] (hn : 2≤n) :
    av (fun u : V F n => ind (thin u)) ≤ (n:ℝ)^2 * size F^2 / size F^n := by
  have a : #(univ.filter (@thin F _ n)) ≤ Fintype.card ((Fin 2 → Fin n) × (Fin 2 → F)) := by
    rw [← card_univ]
    apply card_le_card_of_surjOn rep
    intro u hu
    obtain ⟨p,rfl⟩ := rep_onto hn u (mem_filter.mp hu).2
    exact ⟨p,mem_univ _,rfl⟩
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at a
  rw [av_count,size,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  apply div_le_div_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg _) _)
  unfold size
  exact_mod_cast a
