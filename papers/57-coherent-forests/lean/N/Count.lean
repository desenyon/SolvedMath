module
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
noncomputable section
namespace Coherent
open Set
open scoped Classical

abbrev Ends (E V : Type) := E → V × V
variable {E V : Type}

def In (G : Ends E V) (a : E) (U : Set V) := (G a).1 ∈ U ∧ (G a).2 ∈ U
def occ (G : Ends E V) (D : Set E) (U : Set V) := {a ∈ D | In G a U}
def Sparse (G : Ends E V) (k : ℕ) (D : Set E) :=
  ∀ U : Set V, U.Nonempty → (occ G D U).ncard + k ≤ k*U.ncard
abbrev Forest (G : Ends E V) := Sparse G 1
def Tight (G : Ends E V) (k : ℕ) (D : Set E) (W : Set V) :=
  (occ G D W).ncard + k = k*W.ncard
def part {A : Type} (D : Set E) (f : E → A) (i : A) := {e ∈ D | f e = i}
def Colors {A : Type} (G : Ends E V) (D : Set E) (f : E → A) :=
  ∀ i, Forest G (part D f i)
def Near (X Y : Set E) := (X \ Y).Subsingleton ∧ (Y \ X).Subsingleton

variable {G : Ends E V} {X Y : Set E} {A B : Set V} {k : ℕ} {x : E}

theorem inside (h : In G x A) : A.Nonempty := ⟨_,h.1⟩
theorem grow (h : In G x A) (l : A ⊆ B) : In G x B := ⟨l h.1,l h.2⟩
theorem both (h : In G x A) (g : In G x B) : In G x (A ∩ B) :=
  ⟨⟨h.1,g.1⟩,⟨h.2,g.2⟩⟩

variable [Finite E] [Finite V]

omit [Finite V] in
theorem join {R S : Set E} (a : Disjoint R S) : (R ∪ S).ncard = R.ncard + S.ncard := by
  simpa [disjoint_iff_inter_eq_empty.mp a] using ncard_union_add_ncard_inter R S

omit [Finite V] in
theorem splitCount (R S : Set E) : (R \ S).ncard + (R ∩ S).ncard = R.ncard := by
  rw [←join (by grind : Disjoint (R \ S) (R ∩ S)),show R \ S ∪ R ∩ S = R by grind]

omit [Finite V] in
theorem sparse_sub (h : Sparse G k X) (l : Y ⊆ X) : Sparse G k Y := by
  intro U hu
  exact (Nat.add_le_add_right (ncard_le_ncard (show occ G Y U ⊆ occ G X U from
    fun _ t => ⟨l t.1,t.2⟩)) k).trans (h U hu)

omit [Finite E] [Finite V] in
theorem forest (h : Forest G X) (u : A.Nonempty) :
    (occ G X A).ncard + 1 ≤ A.ncard := by simpa using h A u

omit [Finite V] in
theorem distinct (h : Sparse G k X) (e : x ∈ X) : (G x).1 ≠ (G x).2 := by
  intro eq
  have l := h _ (singleton_nonempty (G x).1)
  have p := (ncard_pos (by toFinite_tac)).mpr (show (occ G X {(G x).1}).Nonempty from
    ⟨x,e,rfl,eq.symm⟩)
  rw [ncard_singleton,mul_one] at l
  omega

theorem combine (h : Sparse G k X) (a : Tight G k X A) (b : Tight G k X B)
    (t : (A ∩ B).Nonempty) : Tight G k X (A ∪ B) ∧ Tight G k X (A ∩ B) := by
  have l := h _ t
  have u := h (A ∪ B) (t.mono (by grind))
  have z := ncard_union_add_ncard_inter (occ G X A) (occ G X B)
  rw [show occ G X A ∩ occ G X B = occ G X (A ∩ B) by ext; simp only [mem_inter_iff,occ,mem_ofPred_eq,In]; tauto] at z
  have v := ncard_le_ncard (show occ G X A ∪ occ G X B ⊆ occ G X (A ∪ B) by
    intro e he; simp only [mem_union,occ,mem_ofPred_eq,In] at *; tauto)
  have w := congrArg (k * ·) (ncard_union_add_ncard_inter A B)
  simp only [mul_add] at w
  unfold Tight at *
  omega
