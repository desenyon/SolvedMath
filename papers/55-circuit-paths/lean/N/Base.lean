module
public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Field.ZMod

@[expose] public section
noncomputable section
namespace Block
open Module Set Submodule
open scoped Classical

abbrev F := ZMod 2
section
variable {K A B : Type} [Field K] [Fintype A] [AddCommGroup B] [Module K B]
  {v : A → B} {S T : Set A}

theorem dim_span (h : LinearIndepOn K v S) :
    finrank K (span K (v '' S)) = S.ncard := by
  have a := finrank_span_eq_card h.linearIndependent
  have z : Set.range (fun x : S => v x.val) = v '' S := by ext x; simp
  rw [← z,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  exact a

theorem aug [Module.Finite K B] (h : LinearIndepOn K v S) (g : LinearIndepOn K v T)
    (l : S.ncard < T.ncard) : ∃ x ∈ T, x ∉ S ∧ LinearIndepOn K v (insert x S) := by
  by_cases u : ∀ x ∈ T, v x ∈ span K (v '' S)
  · have e : span K (v '' T) ≤ span K (v '' S) := by
      apply span_le.mpr
      rintro _ ⟨x,a,rfl⟩
      exact u x a
    rw [← dim_span h,← dim_span g] at l
    exact (not_lt_of_ge (Submodule.finrank_mono e) l).elim
  push Not at u
  obtain ⟨x,hx,z⟩ := u
  have b : x ∉ S := fun a => z (subset_span (mem_image_of_mem _ a))
  exact ⟨x,hx,b,(linearIndepOn_insert b).mpr ⟨h,z⟩⟩

def represented (K : Type) [Field K] {A B : Type} [Fintype A]
    [AddCommGroup B] [Module K B] [Module.Finite K B] (w : A → B) : Matroid A :=
  (IndepMatroid.ofFinite (Set.toFinite univ) (LinearIndepOn K w)
    (linearIndepOn_empty _ _) (fun _ _ h u => h.mono u) (fun _ _ => aug)
    (fun _ _ => subset_univ _)).matroid

variable [Module.Finite K B]

theorem linear_iff : (represented K v).Indep S ↔ LinearIndepOn K v S := by
  unfold represented
  exact IndepMatroid.matroid_indep_iff

theorem bound (h : (represented K v).Indep S) : S.ncard ≤ finrank K B := by
  rw [← dim_span (linear_iff.mp h)]
  exact Submodule.finrank_le _

end

abbrev E (n : ℕ) := Fin n ⊕ Fin n
abbrev V (n : ℕ) := Fin n → F
abbrev Chart (n : ℕ) := Fin n → V n
abbrev Rows (n : ℕ) := {f : Chart n // LinearIndependent F f}
variable {n : ℕ}

theorem many (hn : 0 < n) : 2 ^ ((n-1)*n) ≤ Nat.card (Rows n) := by
  have e : finrank F (V n) = n := by simp [V]
  unfold Rows Chart
  rw [card_linearIndependent (by rw [e]),e,ZMod.card]
  have a : 2 ^ ((n-1)*n) = ∏ _ : Fin n, (2 : ℕ)^(n-1) := by simp [pow_mul]
  rw [a]
  apply Finset.prod_le_prod
  intro i _
  have t : 2 ^ i.val ≤ 2 ^ (n-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have g : (2 : ℕ) ^ n = 2 ^ (n-1) * 2 := by
    conv => lhs; rw [show n = n-1+1 by omega,pow_succ]
  omega

def fill (a : Rows n × Rows n) : E n → V n := Sum.elim a.1.val a.2.val
def mat (a : Rows n × Rows n) := represented F (fill a)

theorem base_of_indep {v : E n → V n} {x : Fin n → E n} (i : Function.Injective x)
    (h : LinearIndependent F (v ∘ x)) : (represented F v).IsBase (range x) := by
  rw [Matroid.isBase_iff_maximal_indep]
  refine ⟨linear_iff.mpr ((linearIndepOn_range_iff i v).mpr h),?_⟩
  intro B a t
  have l := bound a
  rw [show finrank F (V n) = n by simp [V]] at l
  exact (eq_of_subset_of_ncard_le t (by rw [ncard_range_of_injective i,Nat.card_fin]; exact l)).ge

theorem left (a : Rows n × Rows n) :
    (mat a).IsBase (range (Sum.inl : Fin n → E n)) :=
  base_of_indep (v := fill a) Sum.inl_injective a.1.property

theorem right (a : Rows n × Rows n) :
    (mat a).IsBase (range (Sum.inr : Fin n → E n)) :=
  base_of_indep (v := fill a) Sum.inr_injective a.2.property
