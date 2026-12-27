module
public import K.Chiral
@[expose] public section
noncomputable section
namespace Orbit
open Matrix Finset Equiv
open scoped Kronecker ComplexOrder
abbrev Idx (m : ℕ) := Fin 3 × Fin m
abbrev Counts := Fin 3 → Fin 3 → ℕ
variable {m : ℕ}

def magic (m : ℕ) (N : Counts) : Prop :=
  (∀ a, ∑ b, N a b = m) ∧ (∀ b, ∑ a, N a b = m)

def pattern (σ : Perm (Idx m)) : Counts := fun a b =>
  #{i | (σ i).1 = a ∧ i.1 = b}

theorem magic_pattern (σ : Perm (Idx m)) : magic m (pattern σ) := by
  have eq (a b : Fin 3) : pattern σ a b = ∑ i, if (σ i).1 = a ∧ i.1 = b then 1 else 0 := by
    simp only [sum_boole,pattern,Nat.cast_id]
  have lines (a : Fin 3) : (∑ i : Idx m, if i.1 = a then 1 else 0) = m := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp
  constructor
  · intro a
    simp only [eq]
    refine Eq.trans ?_ (lines a)
    rw [sum_comm,←Equiv.sum_comp σ (fun i => if i.1 = a then (1:ℕ) else 0)]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : (σ i).1 = a <;> simp [h]
  · intro b
    simp only [eq]
    refine Eq.trans ?_ (lines b)
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i.1 = b <;> simp [h]

def stacked (s : Fin m → Perm (Fin 3)) : Perm (Idx m) where
  toFun i := (s i.2 i.1,i.2)
  invFun i := ((s i.2).symm i.1,i.2)
  left_inv i := by simp
  right_inv i := by simp

def beta (m : ℕ) (N : Counts) : ℕ :=
  #{s : Fin m → Perm (Fin 3) | pattern (stacked s) = N}

def gamma (Q : Sq m) (N : Counts) : ℂ :=
  ∑ σ : Perm (Idx m) with pattern σ = N, ∏ i, Q (σ i).2 i.2

def mono (w : Matrix (Fin 3) (Fin 3) ℝ) (N : Counts) : ℝ :=
  ∏ a, ∏ b, w a b ^ N a b

theorem mono_eval (w : Matrix (Fin 3) (Fin 3) ℝ) (σ : Perm (Idx m)) :
    mono w (pattern σ) = ∏ i, w (σ i).1 i.1 := by
  let g : Idx m → Fin 3 × Fin 3 := fun i => ((σ i).1,i.1)
  refine Eq.trans ?_ (prod_fiberwise_of_maps_to (g:=g)
    (s:=univ) (t:=univ) (fun _ _ => mem_univ _) (fun i => w (σ i).1 i.1))
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl fun a _ => prod_congr rfl fun b _ => ?_
  have e (i : Idx m) : g i = (a,b) ↔ (σ i).1 = a ∧ i.1 = b := Prod.mk.injEq .. |>.to_iff
  simp only [e,pattern,← prod_const]
  refine prod_congr rfl fun i hi => ?_
  obtain ⟨_,rfl,rfl⟩ := mem_filter.mp hi
  rfl

def patterns (m : ℕ) := univ.image (@pattern m)
theorem pattern_mem (σ : Perm (Idx m)) : pattern σ ∈ patterns m :=
  mem_image_of_mem _ (mem_univ _)
end Orbit
