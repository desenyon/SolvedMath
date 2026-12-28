module
public import N.Grid

@[expose] public section
noncomputable section
namespace Joint
open Set
open scoped Classical

variable {k r : ℕ} {U : Board k r} {F G : Set (Set (Grid k r))}

def Clear (F : Set (Set (Grid k r))) (U : Board k r) : Prop :=
  Full U ∧ ∀ i, Good F (U i)

def faults (F : Set (Set (Grid k r))) (U : Board k r) : Set (Fin k) :=
  {i | ¬ Good F (U i)}

def Fits (F : Set (Set (Grid k r))) := Sparse F r ∧ ∀ H ∈ F, H.ncard + k ≤ k*r

theorem improve (f : Sparse F r) (g : Fits G) (u : Clear F U)
    {i} (e : ¬Good G (U i)) : ∃ V, Clear F V ∧ faults G V ⊂ faults G U := by
  obtain ⟨H,h,t⟩ := bad.mp e
  obtain ⟨j,l⟩ := u.1.find (g.2 H h) i t
  have n : i ≠ j := by
    rintro rfl
    rw [sdiff_eq_empty.mpr t,ncard_empty] at l
    omega
  have d := u.1.apart n
  obtain ⟨a,ha,b,hb,x,y,z,p⟩ := repair f g.1 (u.1.size i) (u.1.size j) d (u.2 i) (u.2 j) h t l
  let V : Board k r := fun m => Equiv.swap a b ⁻¹' U m
  have x' : V i = move (U i) a b := swapped ha (disjoint_right.mp d hb)
  have y' : V j = move (U j) b a := by
    unfold V
    rw [Equiv.swap_comm]
    exact swapped hb (disjoint_left.mp d ha)
  have aux (m) (mi : m ≠ i) (mj : m ≠ j) : V m = U m :=
    unchanged (disjoint_right.mp (u.1.apart mi) ha) (disjoint_right.mp (u.1.apart mj) hb)
  have q : Good G (V i) := x'.symm ▸ z
  refine ⟨V,⟨u.1.permute _,?_⟩,?_,fun b => (b e) q⟩
  · intro m
    by_cases mi : m = i
    · rw [mi,x']; exact x
    by_cases mj : m = j
    · rw [mj,y']; exact y
    rw [aux m mi mj]
    exact u.2 m
  intro m badV goodU
  apply badV
  by_cases mi : m = i
  · rw [mi]; exact q
  by_cases mj : m = j
  · subst m
    rw [y']
    exact p goodU
  rw [aux m mi mj]
  exact goodU

theorem extend (f : Sparse F r) (g : Fits G) (e : ∃ U, Clear F U) :
    ∃ U, Clear F U ∧ Clear G U := by
  obtain ⟨U,u,l⟩ := Set.exists_min_image {U | Clear F U} (fun U => (faults G U).ncard)
    (toFinite _) e
  refine ⟨U,u,u.1,?_⟩
  intro i
  by_contra h
  obtain ⟨V,v,d⟩ := improve f g u h
  exact (ncard_lt_ncard d).not_ge (l V v)

theorem common (f : Fits F) (g : Fits G) : ∃ U, Clear F U ∧ Clear G U := by
  apply extend f.1 g
  have e : ∃ U : Board k r, Clear ∅ U := by
    obtain ⟨U,h⟩ := start k r
    exact ⟨U,h,by simp [Good]⟩
  obtain ⟨U,_,h⟩ := extend (by simp [Sparse]) f e
  exact ⟨U,h⟩
