module
public import Fractional

@[expose] public section
noncomputable section
namespace Independent
open scoped Classical
variable {A : Type} [Fintype A]

def edges (M N : Matroid A) : Set (Set A) := {S | M.Indep S ∧ N.Indep S}

def numbers (H : Set (Set A)) : Set ℕ :=
  {k | ∃ f : Fin k → H, (⋃ i, (f i).val) = Set.univ}

def prices (H : Set (Set A)) : Set ℝ :=
  {r | ∃ y : H → ℝ, (∀ B, 0 ≤ y B) ∧
    (∀ x : A, 1 ≤ ∑ B : H, if x ∈ B.val then y B else 0) ∧ ∑ B, y B = r}

omit [Fintype A] in
theorem family (M N : Matroid A) :
    numbers (edges M N) = {k | Lift.covers M N k} := by
  ext k
  constructor
  · rintro ⟨f,h⟩
    exact ⟨fun i => (f i).val,fun i => (f i).property,
      fun x => Set.mem_iUnion.mp (h.symm ▸ Set.mem_univ x : x ∈ ⋃ i, (f i).val)⟩
  rintro ⟨U,h,g⟩
  exact ⟨fun i => ⟨U i,h i⟩,Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (g x)⟩

theorem restrict_sum (H : Set (Set A)) (f : Set A → ℝ) (h : ∀ S, S ∉ H → f S = 0) :
    ∑ S : H, f S = ∑ S, f S := by
  have a := Fintype.sum_subtype_add_sum_subtype (· ∈ H) f
  have z : ∑ S : (Hᶜ : Set (Set A)), f S = 0 :=
    Finset.sum_eq_zero fun S _ => h S S.property
  exact (add_zero _).symm.trans ((congrArg (_ + ·) z.symm).trans a)

theorem costs (M N : Matroid A) :
    prices (edges M N) = {r | ∃ f, Lift.valid M N f ∧ (∑ S, f S) = r} := by
  ext r
  constructor
  · rintro ⟨y,p,a,h⟩
    let U : edges M N → Set A := Subtype.val
    refine ⟨Lift.weight U y,⟨?_,?_,?_⟩,(Lift.total U y).trans h⟩
    · intro S
      unfold Lift.weight
      exact Finset.sum_nonneg fun i _ => by split; exact p i; exact le_rfl
    · intro S hs
      obtain ⟨i,rfl⟩ := Lift.supported U y S hs
      exact i.property
    intro x
    rw [Lift.count]
    exact a x
  rintro ⟨f,⟨p,a,c⟩,rfl⟩
  have z : ∀ S, S ∉ edges M N → f S = 0 :=
    fun S h => Classical.byContradiction fun b => h (a S b)
  refine ⟨fun S => f S,fun S => p S,?_,restrict_sum _ _ z⟩
  intro x
  have v := restrict_sum (edges M N) (fun S => if x ∈ S then f S else 0)
    (fun S h => by simp [z S h])
  exact (c x).trans_eq v.symm

def binary (M : Matroid A) : Prop :=
  ∃ v : A → (Option (Bool × Fin 3) → ZMod 2), ∀ S, M.Indep S ↔ LinearIndepOn (ZMod 2) v S

theorem counterexample :
    ∃ (A : Type) (_ : Fintype A) (M N : Matroid A),
      Fintype.card A = 13 ∧ M.E = Set.univ ∧ N.E = Set.univ ∧ binary M ∧ binary N ∧
      IsLeast (numbers (edges M N)) 3 ∧ IsLeast (prices (edges M N)) (13 / 7) ∧
      (13 / 7 : ℝ) + 1 < (3 : ℕ) := by
  refine ⟨Lift.E,inferInstance,Lift.mat false,Lift.mat true,?_,rfl,rfl,?_,?_,?_,?_,?_⟩
  · simp [Lift.E,Lift.P,Fintype.card_option]
  · exact ⟨Lift.col false,fun _ => Lift.linear_iff⟩
  · exact ⟨Lift.col true,fun _ => Lift.linear_iff⟩
  · rw [family]; exact Lift.integral
  · rw [costs]; exact Lift.fractional
  norm_num
