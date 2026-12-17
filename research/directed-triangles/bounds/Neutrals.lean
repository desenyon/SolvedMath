import Budget

/-! A singleton neutral set would pair up the endpoints. Their
two lower bounds are incompatible with the total weight. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict
noncomputable section
variable {V : Type} [Fintype V] {r : V → V → Prop} {x y z : V}
  {p q : V → ℤ} {a : ℤ}

theorem Least.reverse (k : Least r) : Least (rev r) :=
  ⟨⟨reverse_oriented k.oriented,reverse_free k.free,k.reflects.reverse.feasible⟩,k.small⟩

theorem Least.private_out (k : Least r) (e : r x y) :
    ∃ z ∈ neutral r x, r y z := by
  obtain ⟨z,yz,nxz⟩ := k.reflects.reverse.private_in (reverse_oriented k.oriented)
    (show rev r y x from e)
  exact ⟨z,(two_steps k.oriented k.free e yz).resolve_left nxz,yz⟩

theorem Least.private_before (k : Least r) (e : r y x) :
    ∃ z ∈ neutral r x, r z y := by
  obtain ⟨z,zy,nzx⟩ := k.reflects.private_in k.oriented e
  exact ⟨z,neutral_swap ((two_steps k.oriented k.free zy e).resolve_left nzx),zy⟩

theorem Levels.neutral_mass (h : Levels r p q a) (k : Least r) (x : V) :
    2*((∑ v, p v)+a) + p x ≤ 9*∑ v ∈ neutral r x, p v := by
  obtain ⟨y,_,l⟩ := k.local_expansion (fun i => (h.left i).le) x
  rw [h.out] at l
  have t := h.out x
  rw [formula] at t
  unfold massOut at l
  omega

open scoped Classical in
theorem Least.singleton_pair (k : Least r) (e : neutral r x = {z}) :
    neutral r z = {x} ∧ firstNeighbors r z = firstNeighbors (rev r) x := by
  classical
  have m : z ∈ neutral r x := e.symm ▸ mem_singleton_self z
  have eq (i) (hi : i ∈ neutral r x) : i = z := mem_singleton.mp (e ▸ hi)
  have fw {i} (xi : r x i) : r i z := by
    obtain ⟨v,hv,iv⟩ := k.private_out xi
    exact eq v hv ▸ iv
  have bw {i} (ix : r i x) : r z i := by
    obtain ⟨v,hv,vi⟩ := k.private_before ix
    exact eq v hv ▸ vi
  constructor
  · ext i
    rw [mem_singleton]
    constructor
    · intro hi
      obtain ⟨ne,e₁,e₂⟩ := mem_neutral.mp hi
      by_contra n
      exact ne (eq i (mem_neutral.mpr ⟨n,fun h => e₂ (fw h),fun h => e₁ (bw h)⟩))
    rintro rfl
    exact neutral_swap m
  ext i
  rw [mem_firstNeighbors,mem_firstNeighbors]
  refine ⟨?_,fun ix => bw ix⟩
  intro zi
  by_contra nx
  have ne : i ≠ x := fun u => (mem_neutral.mp m).2.2 (u ▸ zi)
  have ni := eq i (mem_neutral.mpr ⟨ne,fun h => k.oriented.asymmetric zi (fw h),nx⟩)
  exact k.oriented.loopless z (ni ▸ zi)

theorem Least.two_neutrals (k : Least r) (x : V) : 2 ≤ (neutral r x).card := by
  classical
  obtain ⟨y,hy⟩ := card_pos.mp (k.good.out x)
  obtain ⟨v,hv,_⟩ := k.private_out (mem_firstNeighbors.mp hy)
  have nz := card_pos.mpr (show (neutral r x).Nonempty from ⟨v,hv⟩)
  by_contra! hn
  obtain ⟨z,e⟩ := card_eq_one.mp (show (neutral r x).card = 1 by omega)
  obtain ⟨ez,oz⟩ := k.singleton_pair e
  obtain ⟨p,q,a,h⟩ := k.reflects.levels
  have b := h.neutral_mass k x
  have c := h.neutral_mass k z
  rw [e,sum_singleton] at b
  rw [ez,sum_singleton] at c
  have i := h.out z
  rw [formula,oz] at i
  have j := h.out x
  rw [formula] at j
  have t := triple_score k.oriented x p
  rw [formula,formula,score,e,sum_singleton] at t
  have := h.pos
  omega

end
end Triangle.Strict
