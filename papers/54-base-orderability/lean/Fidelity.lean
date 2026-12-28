module
public import Rainbow

@[expose] public section
namespace Independent
open Set
abbrev E := Fin 12

def baseOrderable (P : Matroid E) : Prop :=
  ∀ X Y, P.IsBase X → P.IsBase Y →
    ∃ f : E → E, Set.BijOn f (X \ Y) (Y \ X) ∧ ∀ i ∈ X \ Y,
      P.IsBase (insert (f i) (X \ {i})) ∧ P.IsBase (insert i (Y \ {f i}))

def covers (P : Set E → Prop) : Set ℕ :=
  {k | ∃ A : Fin k → Set E, (⋃ i, A i) = univ ∧ ∀ i, P (A i)}

theorem coincide (P : Set E → Prop) : covers P = DM.counts P := by
  ext k
  constructor
  · rintro ⟨A,a,b⟩
    refine ⟨A,b,fun x => mem_iUnion.mp ?_⟩
    rw [a]
    exact mem_univ _
  rintro ⟨A,b,a⟩
  exact ⟨A,eq_univ_of_forall (fun x => mem_iUnion.mpr (a x)),b⟩

theorem counterexample :
    ∃ P Q : Matroid (Fin 12),
      P.E = univ ∧ Q.E = univ ∧ baseOrderable P ∧ baseOrderable Q ∧
      (∀ X, P.IsBase X → X.ncard = 6) ∧ (∀ Y, Q.IsBase Y → Y.ncard = 6) ∧
      (∀ X, P.IsBase X ↔ ∃ x : ℕ, DM.book.testBit x = true ∧
        {i : Fin 12 | x.testBit i.val = true} = X) ∧
      (∀ Y, Q.IsBase Y ↔ ∀ i : Fin 12,
        (![1,0,3,2,5,4,7,6,9,8,11,10] : Fin 12 → Fin 12) i ∈ Y ↔ i ∉ Y) ∧
      IsLeast (covers P.Indep) 2 ∧ IsLeast (covers Q.Indep) 2 ∧
      IsLeast (covers (fun I => P.Indep I ∧ Q.Indep I)) 3 := by
  obtain ⟨p,q,h,g,a,b,x,y,z⟩ := DM.negative
  refine ⟨DM.M,DM.N,p,q,h,g,a,b,fun _ => Iff.rfl,fun _ => Iff.rfl,?_,?_,?_⟩
  · rw [coincide]; exact x
  · rw [coincide]; exact y
  rw [coincide]; exact z
