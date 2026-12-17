import Evaluation

/-! Translate the base rows directly from the structural theorems.
Both signs of the equalities are available. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict.Five
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop}
  {x y : V} {p q : V → ℤ} {a : ℤ} {g : Diagram}

namespace Problem
variable (b : Problem r x y p q a g)

theorem hit_eq (m : Mask) (v : V) :
    hits (b.word v) m ↔ ∃ u ∈ b.targets m, r v u := by
  simp only [hits,someBit_iff,Bool.and_eq_true,b.sends_iff]
  constructor
  · rintro ⟨j,mj,e⟩
    exact ⟨b.atV j,(b.label_in m j).mpr mj,e⟩
  rintro ⟨u,hu,e⟩
  obtain ⟨j,mj,rfl⟩ := b.mem_targets.mp hu
  exact ⟨j,mj,e⟩

theorem miss_eq (m : Mask) (v : V) :
    misses (b.word v) m ↔ ∃ u ∈ b.targets m, ¬r u v := by
  simp only [misses,someBit_iff,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    b.receives_iff b.pack.oriented]
  constructor
  · rintro ⟨j,mj,e⟩
    exact ⟨b.atV j,(b.label_in m j).mpr mj,e⟩
  rintro ⟨u,hu,e⟩
  obtain ⟨j,mj,rfl⟩ := b.mem_targets.mp hu
  exact ⟨j,mj,e⟩

theorem missed_eq (i : K) : b.group (fun d => !receives d i) = absent r x (b.atV i) := by
  ext v
  simp only [group,mem_filter,mem_incoming,Bool.not_eq_true',← Bool.not_eq_true,
    b.receives_iff b.pack.oriented,mem_absent]

theorem joint (m : Mask) : b.Holds (jointRow m) := by
  have j : b.group (fun d => hits d full || misses d m) = joined r x y (b.targets m) := by
    ext v
    simp only [group,mem_filter,Bool.or_eq_true,b.hit_eq,b.miss_eq,b.all_eq,
      joined,mem_union,crossInto,mem_incoming,mem_uncovered]
    constructor
    · rintro ⟨vx,t|⟨u,hu,e⟩⟩
      · exact .inl ⟨vx,t⟩
      exact .inr ⟨u,hu,vx,e⟩
    rintro (⟨vx,t⟩|⟨u,hu,vx,e⟩)
    · exact ⟨vx,.inl t⟩
    exact ⟨vx,.inr ⟨u,hu,e⟩⟩
  have e : b.group (fun d => hits d full && !hits d m) = elsewhere r x y (b.targets m) := by
    ext v
    simp only [group,mem_filter,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
      b.hit_eq,b.all_eq,elsewhere,mem_sdiff,crossInto]
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,fun w => h.2.2 w.2⟩,
      fun h => ⟨h.1.1,h.1.2,fun w => h.2 ⟨h.1.1,w⟩⟩⟩
  have g := b.one.charged b.pack b.lev (b.sub m)
  unfold charge at g
  simp only [Holds,jointRow,val_sub,val_add,val_times,val_excess,val_loss,val_region,j,e]
  omega

theorem partialCost (m : Mask) : b.Holds (partialRow m) := by
  have e : b.group (fun d => hits d (compl m)) = discard r x y (b.targets m) := by
    ext i
    simp only [group,mem_filter,b.hit_eq,b.compl_eq,discard,crossInto]
  have g := b.one.bypass_set b.pack b.lev (b.sub m)
  simp only [Holds,partialRow,val_sub,val_times,val_excess,val_units,val_region,e]
  omega

theorem gap : b.value gapRow = 0 := by
  have e : b.group (fun _ => true) = incoming r x := by ext; simp [group]
  have g := b.one.side_gap b.pack b.lev
  simp only [gapRow,val_sub,val_times,val_region,e,val_units,b.all_eq,val_loss,val_gain]
  omega

theorem level (i : K) : b.value (levelRow g i) = 0 := by
  have t := b.one.balance b.pack b.lev (b.member i)
  have w : weight p {b.atV i} = p (b.atV i) := sum_singleton _ _
  simp only [levelRow,missedAt,val_sub,val_add,val_times,val_region,b.missed_eq,
    val_units,b.all_eq,b.singleton_eq,w,b.out_eq,val_loss]
  omega

theorem positive {f : Form} (e : b.value f = 0) : b.Holds f := e.le
theorem negative {f : Form} (e : b.value f = 0) : b.Holds (-f) := by
  simp [Holds,e]

theorem sink (i : K) : b.Holds (sinkRow g i) := by
  let D : Finset V := {b.atV i}
  have sub : D ⊆ firstNeighbors r y := singleton_subset_iff.mpr (mem_firstNeighbors.mpr (b.member i))
  have e : uncovered r x D = absent r x (b.atV i) := by ext; simp [D]
  have ne : uncovered r x D ≠ incoming r x := by
    obtain ⟨v,iv,vx⟩ := b.pack.via (neutral_swap ((b.one.targets b.pack _).mp (b.member i)))
    intro t
    have m : v ∈ absent r x (b.atV i) := e ▸ (t.symm ▸ mem_incoming.mpr vx : v ∈ uncovered r x D)
    exact (mem_absent.mp m).2 iv
  have u : b.targets (fun j => decide (j ≠ i) && !g j i) = unguardedU r y D := by
    ext v
    rw [b.mem_targets,unguardedU,mem_filter,mem_firstNeighbors,b.onto]
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',← Bool.not_eq_true,
      b.edges,D,mem_singleton,forall_eq]
    constructor
    · rintro ⟨j,⟨n,w⟩,rfl⟩
      exact ⟨⟨j,rfl⟩,fun z => n (b.inj z),w⟩
    rintro ⟨⟨j,rfl⟩,n,w⟩
    exact ⟨j,⟨fun z => n (congrArg b.atV z),w⟩,rfl⟩
  have c : b.group (fun d => sends d i) = crossInto r x D := by ext; simp [group,crossInto,D]
  have m := b.one.subset_bound b.pack b.lev sub ne
  rw [e] at m
  have hp : 0 ≤ weight p (commonU r y D) := sum_nonneg fun j _ => (b.lev.left j).le
  simp only [Holds,sinkRow,missedAt,val_sub,val_add,val_times,val_excess,val_region,
    b.missed_eq,val_units,c,u]
  omega

end Problem
end
end Triangle.Strict.Five
