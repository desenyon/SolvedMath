module
public import N.Bases

@[expose] public section
noncomputable section
namespace DM
open Set

def joint (X : Set Pt) := M.Indep X ∧ N.Indep X

def counts (P : Set Pt → Prop) : Set ℕ :=
  {k | ∃ f : Fin k → Set Pt, (∀ i, P (f i)) ∧ ∀ x, ∃ i, x ∈ f i}

theorem two {P : Matroid Pt} (rank : ∀ B, P.IsBase B → B.ncard = 6)
    {A B} (a : P.IsBase A) (b : P.IsBase B) (cover : ∀ i, i ∈ A ∨ i ∈ B) :
    IsLeast (counts P.Indep) 2 := by
  constructor
  · refine ⟨![A,B],?_,?_⟩
    · intro i
      fin_cases i
      · exact a.indep
      exact b.indep
    intro i
    rcases cover i with x|x
    · exact ⟨0,x⟩
    exact ⟨1,x⟩
  rintro k ⟨f,h,c⟩
  by_contra! le
  obtain ⟨i,_⟩ := c 0
  obtain ⟨S,s,t⟩ := (h i).exists_isBase_superset
  have u : S = univ := by
    apply eq_univ_of_forall
    intro j
    obtain ⟨r,hr⟩ := c j
    exact t ((show r = i by omega) ▸ hr)
  have e := rank S s
  rw [u] at e
  simp [Pt] at e

theorem aloneM : IsLeast (counts M.Indep) 2 := by
  apply two sizeM (A := decode 63) (B := decode 4032) left right
  change ∀ i : Pt, Nat.testBit 63 i.val = true ∨ Nat.testBit 4032 i.val = true
  decide +kernel

theorem aloneN : IsLeast (counts N.Indep) 2 := by
  apply two sizeN (A := decode 1365) (B := decode 2730) even odd
  change ∀ i : Pt, Nat.testBit 1365 i.val = true ∨ Nat.testBit 2730 i.val = true
  decide +kernel

theorem common {x : ℕ} (h : book.testBit x = true)
    (t : ∀ i : Pt, x.testBit (mate i).val = true ↔ ¬x.testBit i.val = true) :
    joint (decode x) :=
  ⟨(show M.IsBase (decode x) from (show Family _ from ⟨x,h,rfl⟩)).indep,
   (show N.IsBase (decode x) from (show Transversal _ from t)).indep⟩

theorem together : IsLeast (counts joint) 3 := by
  constructor
  · refine ⟨![decode 1366,decode 1385,decode 2709],?_,?_⟩
    · intro i
      fin_cases i
      · exact common (x := 1366) (by decide +kernel) (by decide +kernel)
      · exact common (x := 1385) (by decide +kernel) (by decide +kernel)
      exact common (x := 2709) (by decide +kernel) (by decide +kernel)
    have t : ∀ i : Pt, Nat.testBit 1366 i.val = true ∨ Nat.testBit 1385 i.val = true ∨
        Nat.testBit 2709 i.val = true := by decide +kernel
    intro i
    rcases t i with h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    exact ⟨2,h⟩
  rintro k ⟨f,h,c⟩
  by_contra! le
  obtain ⟨i,_⟩ := c 0
  have hi := i.isLt
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨k-1,by omega⟩
  apply no_cover _ _ (h a).1 (h a).2 (h b).1 (h b).2
  apply eq_univ_of_forall
  intro x
  obtain ⟨j,hj⟩ := c x
  rcases show j = a ∨ j = b by simp only [Fin.ext_iff,a,b]; omega with rfl|rfl
  · exact Or.inl hj
  exact Or.inr hj

theorem negative :
    M.E = univ ∧ N.E = univ ∧ Order M.IsBase ∧ Order N.IsBase ∧
    (∀ B, M.IsBase B → B.ncard = 6) ∧ (∀ B, N.IsBase B → B.ncard = 6) ∧
    IsLeast (counts M.Indep) 2 ∧ IsLeast (counts N.Indep) 2 ∧ IsLeast (counts joint) 3 :=
  ⟨rfl,rfl,first_order,pair_order,sizeM,sizeN,aloneM,aloneN,together⟩
