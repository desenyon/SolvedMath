module
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Field.ZMod

@[expose] public section
noncomputable section
namespace Lift
open Module Set Submodule
open scoped Classical

abbrev F := ZMod 2
abbrev P := Fin 3 × Bool
abbrev E := Option (Bool × P)
abbrev D := Option (Bool × Fin 3)
abbrev V := D → F

def bit (s : Bool) : F := if s then 1 else 0

/-- False selects the lifted graphic block, true the lifted partition block. -/
def col (m : Bool) : E → V
  | none, d => if d = none then 1 else 0
  | some (_,_,s), none => if m then bit s else 1
  | some (b,i,s), some (c,j) =>
    if b = c then (if i = j then 1 else 0) + (if m then 0 else bit s) else 0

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

theorem vanish (f : A → K) (h : ∀ x, x ∉ S → f x = 0) (v : A → B) :
    ∑ x : S, f x • v x = ∑ x, f x • v x := by
  have u := Fintype.sum_subtype_add_sum_subtype (· ∈ S) (fun x => f x • v x)
  have vv : ∑ x : (Sᶜ : Set A), f x • v x = (0 : B) :=
    Finset.sum_eq_zero fun x _ => by rw [h x x.property,zero_smul]
  exact (add_zero _).symm.trans ((congrArg (_ + ·) vv.symm).trans u)

theorem criterion : LinearIndepOn K v S ↔ ∀ f : A → K, (∀ x, x ∉ S → f x = 0) →
    (∑ x, f x • v x) = 0 → ∀ x, f x = 0 := by
  rw [LinearIndepOn,Fintype.linearIndependent_iff]
  constructor
  · intro h f a r x
    by_cases u : x ∈ S
    · exact h (fun y => f y) ((vanish f a v).trans r) ⟨x,u⟩
    exact a x u
  intro h g hg x
  let f : A → K := fun y => if hy : y ∈ S then g ⟨y,hy⟩ else 0
  have z : ∀ y, y ∉ S → f y = 0 := fun y hy => dite_eq_right hy
  have vv : ∑ y, f y • v y = 0 := by
    rw [← vanish f z v]
    simpa [f] using hg
  simpa [f] using h f z vv x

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

theorem test : (represented K v).Indep S ↔ ∀ f : A → K, (∀ x, x ∉ S → f x = 0) →
    (∑ x, f x • v x) = 0 → ∀ x, f x = 0 := linear_iff.trans criterion

end
variable {S : Set E} {m : Bool}

def mat (m : Bool) : Matroid E := represented F (col m)

theorem capacity (h : (mat m).Indep S) : S.ncard ≤ 7 := by
  have a := bound (K := F) (v := col m) h
  simpa [V,D,Fintype.card_option] using a

theorem kernel : (mat m).Indep S ↔ ∀ f : E → F, (∀ x, x ∉ S → f x = 0) →
    (∑ x, f x • col m x) = 0 → ∀ x, f x = 0 := test (K := F) (v := col m)
