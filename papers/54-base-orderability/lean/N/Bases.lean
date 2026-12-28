module
public import N.Catalogue
public import N.Pair

@[expose] public section
namespace DM
open Set
noncomputable section

theorem first_order : Order Family := by
  apply order_of_match
  rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  obtain ⟨w,hw⟩ := catalogue hx
  obtain ⟨v,hv⟩ := catalogue hy
  rcases lt_trichotomy y x with h|rfl|h
  · exact ordered_matching hy hw hv h
  · exact ⟨fun _ _ => False,by simp⟩
  exact (ordered_matching hx hv hw h).flip

def realize (P : Set Pt → Prop) (e : ∃ X, P X) (h : Order P) : Matroid Pt :=
  Matroid.ofIsBaseOfFinite (Set.toFinite univ) P e
    (fun X Y x y i hi => by
      obtain ⟨f,g,z⟩ := h X Y x y
      exact ⟨f i,g.mapsTo hi,(z i hi).1⟩) (fun B _ => subset_univ B)

theorem left : Family (decode 63) := ⟨63,by decide +kernel,rfl⟩
theorem right : Family (decode 4032) := ⟨4032,by decide +kernel,rfl⟩

theorem even : Transversal (decode 1365) := by
  change ∀ i : Pt, Nat.testBit 1365 (mate i).val = true ↔ ¬Nat.testBit 1365 i.val = true
  decide +kernel

theorem odd : Transversal (decode 2730) := by
  change ∀ i : Pt, Nat.testBit 2730 (mate i).val = true ↔ ¬Nat.testBit 2730 i.val = true
  decide +kernel

def M := realize Family ⟨_,left⟩ first_order
def N := realize Transversal ⟨_,even⟩ pair_order

theorem card_left : (decode 63).ncard = 6 := by
  have e : decode 63 = ↑({0,1,2,3,4,5} : Finset Pt) := by
    ext i
    change Nat.testBit 63 i.val = true ↔ i ∈ ({0,1,2,3,4,5} : Finset Pt)
    revert i
    decide +kernel
  rw [e,ncard_coe_finset]
  decide

theorem card_even : (decode 1365).ncard = 6 := by
  have e : decode 1365 = ↑({0,2,4,6,8,10} : Finset Pt) := by
    ext i
    change Nat.testBit 1365 i.val = true ↔ i ∈ ({0,2,4,6,8,10} : Finset Pt)
    revert i
    decide +kernel
  rw [e,ncard_coe_finset]
  decide

theorem sizeM (B) (h : M.IsBase B) : B.ncard = 6 :=
  (h.ncard_eq_ncard_of_isBase (show M.IsBase _ from left)).trans card_left

theorem sizeN (B) (h : N.IsBase B) : B.ncard = 6 :=
  (h.ncard_eq_ncard_of_isBase (show N.IsBase _ from even)).trans card_even

theorem tight {P : Matroid Pt} (rank : ∀ B, P.IsBase B → B.ncard = 6)
    {X Y} (x : P.Indep X) (y : P.Indep Y) (e : X ∪ Y = univ) :
    P.IsBase X ∧ P.IsBase Y ∧ Y = Xᶜ := by
  obtain ⟨A,a,xa⟩ := x.exists_isBase_superset
  obtain ⟨B,b,yb⟩ := y.exists_isBase_superset
  have he := ncard_union_add_ncard_inter X Y
  have u : (univ : Set Pt).ncard = 12 := by simp [Pt]
  rw [e,u] at he
  have lx := ncard_le_ncard xa
  have ly := ncard_le_ncard yb
  have aa := rank A a
  have bb := rank B b
  have empty : X ∩ Y = ∅ := (ncard_eq_zero (toFinite _)).mp (by omega)
  refine ⟨(eq_of_subset_of_ncard_le xa (by omega)).symm ▸ a,
    (eq_of_subset_of_ncard_le yb (by omega)).symm ▸ b,?_⟩
  exact Set.ext fun i => by
    have g : i ∈ X ∪ Y := e.symm ▸ mem_univ i
    have h : i ∉ X ∩ Y := by rw [empty]; simp
    simp only [mem_union,mem_inter_iff,mem_compl_iff] at *
    tauto

theorem no_cover (X Y) (a : M.Indep X) (b : N.Indep X) (c : M.Indep Y)
    (d : N.Indep Y) (e : X ∪ Y = univ) : False := by
  obtain ⟨x,y,rfl⟩ := tight sizeM a c e
  exact obstruction x y (tight sizeN b d e).1
