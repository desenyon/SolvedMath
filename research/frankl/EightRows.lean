import Deterministic

/-! Two valid laws need not give a higher constant by changing their
relative coefficients. This family itself has an element in every row. -/
open Finset
namespace Frankl.Eight
noncomputable section

abbrev V := Fin 5
def F : Finset (Finset V) :=
  {{2,3},{1,2,3},{2,4},{0,2,4},{2,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,3,4}}

def rows (i : ↥F) := i.val
def one (_ : ↥F) : ℝ := 1

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem small : (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) ∧
    (∀ A ∈ F, 2 ∈ A ∧ 2 ≤ A.card) ∧
    (∀ A ∈ F, 3 ∉ A → insert 0 A ∈ F) ∧
    (∀ A ∈ F, insert 1 (A.erase 3) ∈ F.image (fun B => B.erase 3)) ∧
    (univ : Finset V) ∈ F ∧ ({0,2,4} : Finset V) ∈ F ∧ F.card = 8 ∧
    (F.filter fun A => 3 ∈ A).card = 6 ∧
    (F.filter fun A => 0 ∈ A).card = 3 ∧
    (F.filter fun A => 1 ∈ A).card = 3 := by
  repeat' apply And.intro
  all_goals decide +kernel

open scoped Classical

theorem table : Table rows :=
  original_table (fun _ a _ b => small.1 _ a _ b)
    ⟨univ,small.2.2.2.2.1,3,mem_univ _⟩

theorem full (i : V) : i ∈ ground rows :=
  row_sub rows ⟨univ,small.2.2.2.2.1⟩ (mem_univ i)

theorem low_table : Table (lowerRow rows 3) := by
  constructor
  · exact fun _ _ h => Subtype.ext (Subtype.ext h)
  · intro i j
    apply lower_iff.mpr
    obtain ⟨a,ha⟩ := i.property
    obtain ⟨c,hc⟩ := j.property
    obtain ⟨k,hk⟩ := table.join a c
    rw [ha,hc] at hk
    exact ⟨⟨k,hk⟩,fun n => (mem_union.mp n).elim (missing i.val.property) (missing j.val.property)⟩
  have a : ∃ k, rows k = {0,2,4} := ⟨⟨_,small.2.2.2.2.2.1⟩,rfl⟩
  obtain ⟨j,hj⟩ := lower_iff.mpr (And.intro a (by decide : (3:V) ∉ ({0,2,4}:Finset V)))
  exact ⟨j,0,by rw [hj];simp⟩

theorem low : Common (lowerRow rows 3) (atom 0) := by
  apply low_table.adjoin
  intro i
  apply lower_iff.mpr
  obtain ⟨j,hj⟩ := i.property
  have n := missing i.val.property
  have e : insert 0 i.val.val ∈ F := by
    rw [← hj]
    exact small.2.2.1 j.val j.property (by change (3:V) ∉ rows j;rw [hj];exact n)
  exact ⟨⟨⟨_,e⟩,rfl⟩,by simp [lowerRow,n]⟩

theorem proj : Common (traceRow rows (kept rows 3)) (atom 1) := by
  have ne : (kept rows 3).Nonempty := ⟨1,mem_erase.mpr ⟨by decide,full _⟩⟩
  apply (table.project ne (erase_subset _ _)).adjoin
  intro i
  obtain ⟨a,ha⟩ := mem_traces.mp i.property
  rw [view] at ha
  obtain ⟨B,b,e⟩ := mem_image.mp (small.2.2.2.1 _ a.property)
  have m : B.erase 3 ∈ traces rows (kept rows 3) :=
    mem_traces.mpr ⟨⟨B,b⟩,view _ _ _⟩
  exact ⟨⟨_,m⟩,by change B.erase 3 = insert 1 i.val;rw [← ha];exact e⟩

theorem counts : size one = 8 ∧ freq rows one 3 = 6 ∧ freq rows one 0 = 3 ∧ freq rows one 1 = 3 := by
  have e (x : V) : freq rows one x = ((F.filter (fun A => x ∈ A)).card:ℝ) := by
    unfold freq one rows
    rw [sum_coe_sort F (fun A => if x ∈ A then (1:ℝ) else 0),sum_boole]
  obtain ⟨n,k,l,m⟩ := small.2.2.2.2.2.2
  rw [e,e,e,k,l,m]
  norm_num [size,one,n]

theorem limited (k a : ℝ)
    (h : k * size one ≤ freq rows one 3 +
      a * mean (ground (lowerRow rows 3)) (atom 0) (freq rows one) +
      (2*k-a) * mean (kept rows 3) (atom 1) (freq rows one)) : k ≤ 3 := by
  have l : (0:V) ∈ ground (lowerRow rows 3) := by
    by_contra n
    have e := low.norm
    simp [atom,n] at e
  have u : (1:V) ∈ kept rows 3 := mem_erase.mpr ⟨by decide,full _⟩
  rw [atom_mean l,atom_mean u,counts.1,counts.2.1,counts.2.2.1,counts.2.2.2] at h
  linarith

theorem obstruction :
    Table rows ∧ Mass rows one ∧
    Common (lowerRow rows 3) (atom 0) ∧
    Common (traceRow rows (kept rows 3)) (atom 1) ∧
    freq rows one 2 = size one ∧
    ∀ k a : ℝ, 3 < k →
      freq rows one 3 +
      a * mean (ground (lowerRow rows 3)) (atom 0) (freq rows one) +
      (2*k-a) * mean (kept rows 3) (atom 1) (freq rows one) < k * size one := by
  refine ⟨table,⟨fun _ => zero_le_one,fun _ _ _ => le_rfl⟩,low,proj,?_,
    fun k a h => lt_of_not_ge (fun z => h.not_ge (limited k a z))⟩
  apply sum_congr rfl
  intro i _
  exact ite_eq_left (small.2.1 _ i.property).1
end
end Frankl.Eight
