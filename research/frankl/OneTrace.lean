import Truncation

/-! The exact obstruction for a trace appearing twice and no other
duplication. Its criterion is independent of how other traces lift. -/
open Finset
namespace Frankl.Twins
noncomputable section
open Joint
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {x y : V} {s : Views r x}

def One (r : X → Finset V) (x : V) (s : Views r x) : Prop :=
  bothRows r x = {s}

theorem One.iff_twin (a : One r x s) (i : Views r x) : Twin r x i ↔ i = s := by
  rw [← mem_both,show bothRows r x = {s} from a,mem_singleton]

theorem One.score (a : One r x s) (u : Views r x → ℝ)
    (h : ∀ i, ¬ Twin r x i → u i = 0) (y : V) :
    Frankl.score (P r x) u y = u s * (sign y s.val:ℝ) := by
  unfold Frankl.score
  rw [sum_eq_single_of_mem s (mem_univ _)]
  intro i _ ne
  rw [h i (fun t => ne ((a.iff_twin i).mp t)),zero_mul]

theorem combined (r : X → Finset V) (w : X → ℝ) (v : Views r x → ℝ) (hy : y ∈ kept r x) :
    score r w y + score (P r x) v y =
    score (P r x) (heavy r w x + v) y + score (P r x) (cheap r w x) y := by
  rw [score_add,split_score _ _ hy,add_right_comm]

def Deficit {Y : Type} [Fintype Y] (p : Y → Finset V) (j : Y) : Prop :=
  ∃ g e, Mass p g ∧ 0 ≤ e ∧ e ≤ g j ∧
    ∀ y ∈ ground p, score p g y + e * (sign y (p j):ℝ) < 0

theorem ground_eq (r : X → Finset V) (x : V) : ground (P r x) = kept r x :=
  trace_ground (erase_subset _ _)

theorem one_block (t : Table r) (a : One r x s) :
    Block r (P r x) ↔ Deficit (P r x) s := by
  constructor
  · rintro ⟨w,v,m,n,bad⟩
    refine ⟨heavy r w x + v,cheap r w x s,mass_add (heavy_mass ⟨t,m⟩ x) n,
      cheap_pos m s,(cheap_le w s).trans (le_add_of_nonneg_right (n.pos _)),?_⟩
    intro y hy
    have h := bad y hy
    rw [ground_eq] at hy
    rw [combined _ _ _ hy,a.score _ (fun _ => cheap_zero m)] at h
    exact h
  rintro ⟨g,e,m,he,h,bad⟩
  refine ⟨clip g e,tail g e,clip_mass m he,tail_mass m e,?_⟩
  intro y hy
  have k := bad y hy
  rw [ground_eq] at hy
  have z (i : Views r x) (l : ¬ Twin r x i) : extra g e i = 0 := by simp [extra,l]
  rw [clipped t m he hy,a.score _ z,extra,ite_eq_left ((a.iff_twin s).mpr rfl),min_eq_right h]
  exact k

theorem one_transfer (t : Table r) (o : Table (P r x)) (a : One r x s) :
    Transfer r (P r x) ↔ ¬ Deficit (P r x) s := by
  rw [← one_block t a,← block_iff r o,not_not]
end
end Frankl.Twins
