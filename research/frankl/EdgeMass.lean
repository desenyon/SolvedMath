import CubeCount

/-! The smaller copy of each repeated trace is the weight at
the lower endpoint of the corresponding internal edge. -/
open Finset
namespace Frankl.Cube
noncomputable section
open scoped Classical
open Twins
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {x : V} {w : X → ℝ}

def paired (r : X → Finset V) (w : X → ℝ) (x : V) : ℝ := ∑ i, cheap r w x i
def total (r : X → Finset V) (w : X → ℝ) : ℝ := ∑ x ∈ ground r, paired r w x

theorem paired_eq (b : Rows r w) (x : V) :
    paired r w x = ∑ a ∈ starts r univ x, w a := by
  have m : ∀ a ∈ starts r univ x, proj r x a ∈ univ := fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to m w]
  apply sum_congr rfl
  intro i _
  have e (a) : a ∈ (starts r univ x).filter (fun j => proj r x j = i) ↔
      r a = i.val ∧ ∃ j, r j = insert x i.val := by
    rw [mem_filter,start_iff]
    constructor
    · rintro ⟨⟨_,n,j,_,h⟩,p⟩
      have g : r a = i.val := by
        have l : r a ∩ kept r x = i.val := congrArg Subtype.val p
        rwa [view,erase_eq_of_notMem n] at l
      exact ⟨g,j,by rw [h,g]⟩
    rintro ⟨g,j,h⟩
    refine ⟨⟨mem_univ _,g.symm ▸ missing i.property,j,mem_univ _,by rw [h,g]⟩,Subtype.ext ?_⟩
    change r a ∩ kept r x = i.val
    rw [view,g,erase_eq_of_notMem (missing i.property)]
  by_cases v : ∃ j, r j = insert x i.val
  · have d : (starts r univ x).filter (fun j => proj r x j = i) =
        univ.filter (fun a => r a = i.val) := by ext a; simp only [e,v,and_true,mem_filter,mem_univ,true_and]
    rw [b.cheap_of_upper i v,d,sum_filter]
    rfl
  have d : (starts r univ x).filter (fun j => proj r x j = i) = ∅ := by
    ext a
    simp only [e,v,and_false,notMem_empty]
  rw [cheap_of_absent b.mass i v,d,sum_empty]

theorem paired_mark {s : Finset X} (t : Table r) (h : UpperRows r s) (x : V) :
    paired r (mark s) x = ((starts r s x).card:ℝ) := by
  rw [paired_eq ⟨t,marked_mass h⟩]
  have e : (starts r univ x).filter (fun i => i ∈ s) = starts r s x := by
    ext i
    rw [mem_filter,start_iff,start_iff]
    constructor
    · rintro ⟨⟨_,n,j,_,g⟩,a⟩
      exact ⟨a,n,j,h a (by rw [g];exact subset_insert _ _),g⟩
    rintro ⟨a,n,j,_,g⟩
    exact ⟨⟨mem_univ _,n,j,mem_univ _,g⟩,a⟩
  simp only [mark,sum_boole,e]

theorem total_mark {s : Finset X} (t : Table r) (h : UpperRows r s) :
    total r (mark s) = (edges r s (ground r) : ℝ) := by
  simp only [total,paired_mark t h,edges,Nat.cast_sum]

theorem total_layer (t : Table r) {u v : X → ℝ} (a : Mass r u) (b : Mass r v)
    {d : ℝ} (k : 0 ≤ d) :
    total r (layer u v d) = total r u + d * total r v := by
  simp only [total,paired_eq ⟨t,a.add_layer b k⟩,paired_eq ⟨t,a⟩,paired_eq ⟨t,b⟩,
    layer,sum_add_distrib,mul_sum]
end
end Frankl.Cube
