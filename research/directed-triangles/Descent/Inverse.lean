import Descent.Pair

/-! Each group is the first predecessor of another group. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W] {r : V → V → Prop}
  {s : W → W → Prop} {T : Finset V} {S : Finset W} {g : V → W} {d : ℕ}
  {x y z w : V} {i j a t : W}


variable (k : Wheel s S)
include k

theorem Wheel.back (ha : a ∈ S) : ∃ t ∈ S, First s (leftRows s S t) a := by
  classical
  obtain ⟨p,hp,e⟩ := k.cover a ha
  obtain ⟨u,hu,eu,_⟩ := k.escape hp ha e
  have comp : CompleteOn (fun i j => s j i) (rightRows s S a) :=
    fun i hi j hj hn => (k.after a ha i hi j hj hn).symm
  obtain ⟨t,ht⟩ := comp.source (reverse_oriented k.hr) (reverse_free k.ht)
    ⟨u,mem_right.mpr ⟨hu,eu⟩⟩
  obtain ⟨hts,eat⟩ := mem_right.mp ht.1
  have hat : a ∈ leftRows s S t := mem_left.mpr ⟨ha,eat⟩
  have he : insert a ((rightRows s S a).erase t) = leftRows s S t := by
    apply eq_of_subset_of_card_le
    · apply insert_subset hat
      intro v hv
      obtain ⟨hne,hv⟩ := mem_erase.mp hv
      exact mem_left.mpr ⟨(mem_right.mp hv).1,ht.2 v hv hne⟩
    rw [card_insert_of_notMem (by simp [k.hr.loopless]),card_erase_add_one ht.1,
      k.regular hts,k.out_eq hts ha]
  refine ⟨t,hts,hat,?_⟩
  intro v hv hne
  rw [← he] at hv
  exact (mem_right.mp (mem_erase.mp ((mem_insert.mp hv).resolve_left hne)).2).2

omit k in
theorem directions (hi : i ∈ S) (t : W) :
    i = t ∨ s i t ∨ s t i ∨ i ∈ absent s S t := by
  by_cases he : i = t
  · exact .inl he
  by_cases e : s i t
  · exact .inr (.inl e)
  by_cases f : s t i
  · exact .inr (.inr (.inl f))
  exact .inr (.inr (.inr (mem_absent.mpr ⟨hi,mem_neutral.mpr ⟨Ne.symm he,e,f⟩⟩)))


end
end Triangle
