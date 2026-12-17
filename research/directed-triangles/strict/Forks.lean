import Indivisible

/-! The path results of the local tournament analysis apply directly
to the weighted obstruction, without a degree assumption. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] [Nonempty V] {r : V → V → Prop}

omit [Nonempty V] in
theorem Packed.predecessors (k : Packed r) (x : V) : ∃ y, r y x := by
  obtain ⟨y,hy⟩ := card_pos.mp (k.reflects.reverse.feasible.out x)
  exact ⟨y,(mem_firstNeighbors (r := rev r)).mp hy⟩

theorem Packed.not_local (k : Packed r) (h : LocalTournament r univ) : False := by
  classical
  have wheel : Wheel r univ := by
    refine ⟨k.paths,h,?_⟩
    intro x _
    obtain ⟨y,hy⟩ := k.predecessors x
    exact ⟨y,mem_univ _,hy⟩
  have zero (v : V) : evalRow (rev r) (fun _ => 1) v = 0 := by
    rw [formula]
    simp only [sum_const,nsmul_eq_mul,mul_one,card_univ]
    have e : firstNeighbors (rev r) v = leftRows r univ v := by ext;simp [rev]
    have m := wheel.order (mem_univ v)
    rw [card_univ] at m
    rw [e,wheel.regular (mem_univ _)]
    omega
  obtain ⟨w,_,hp⟩ := k.good
  have l := sum_pos (fun i _ => hp i) (univ_nonempty (α := V))
  have t := duality r w (fun _ => 1)
  simp only [one_mul,zero,mul_zero,sum_const_zero] at t
  exact l.ne' t

theorem Packed.forks (k : Packed r) :
    ¬ OutTournaments r univ ∧ ¬∀ x ∈ (univ : Finset V), CompleteOn r (leftRows r univ x) :=
  ⟨fun h => k.not_local ⟨fun _ hx => k.paths.before h hx,h⟩,
    fun h => k.not_local ⟨h,fun _ hx => k.paths.after h hx⟩⟩

omit [Nonempty V] in
theorem paths_connected (h : SquarePaths r univ) : Irreducible r := by
  intro U hu hc
  obtain ⟨x,hx⟩ := hu
  apply eq_univ_of_forall
  intro y
  by_cases e : x = y
  · exact e ▸ hx
  by_cases f : r x y
  · exact hc hx f
  by_cases g : r y x
  · obtain ⟨i,_,j,_,a,b,c⟩ := h.sq y (mem_univ _) x (mem_univ _) g
    exact hc (hc (hc hx a) b) c
  obtain ⟨v,_,a,b⟩ := h.via x (mem_univ _) y (mem_univ _)
    (mem_neutral.mpr ⟨Ne.symm e,f,g⟩)
  exact hc (hc hx a) b

end
end Triangle.Strict
