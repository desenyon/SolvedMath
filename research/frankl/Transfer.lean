import Optimize

/-! Success on both the original table and the projection, with
probabilities on the retained coordinates. A scalar alternative. -/
open Finset
namespace Frankl.Joint
noncomputable section
variable {V X Y : Type} [DecidableEq V] [Fintype X] [Fintype Y]
    {r : X → Finset V} {s : Y → Finset V} {p : V → ℝ}

def Transfer (r : X → Finset V) (s : Y → Finset V) : Prop :=
  ∃ p, Common s p ∧ ∀ w, Mass r w → 0 ≤ mean (ground s) p (score r w)

def Block (r : X → Finset V) (s : Y → Finset V) : Prop :=
  ∃ w v, Mass r w ∧ Mass s v ∧ ∀ y ∈ ground s, score r w y + score s v y < 0

theorem freq_mean (r : X → Finset V) (w : X → ℝ) (l : Law s p) :
    mean (ground s) p (score r w) = 2 * mean (ground s) p (freq r w) - size w := by
  simp only [mean,score_freq,mul_sub,sum_sub_distrib,mul_left_comm (p _) 2,
    ← sum_mul,l.norm,one_mul,← mul_sum]

theorem block_iff (r : X → Finset V) (t : Table s) : ¬ Transfer r s ↔ Block r s := by
  let C (f : (X → ℝ) × (Y → ℝ)) := Mass r f.1 ∧ Mass s f.2
  let g (f : (X → ℝ) × (Y → ℝ)) (y : V) := score r f.1 y + score s f.2 y
  have a : Mass r (fun _ => 0) := ⟨fun _ => le_rfl,fun _ _ _ => le_rfl⟩
  have b : Mass s (fun _ => 0) := ⟨fun _ => le_rfl,fun _ _ _ => le_rfl⟩
  have co : ConeOfTests C g := by
    rintro ⟨w,v⟩ ⟨w',v'⟩ ⟨u,z⟩ ⟨u',z'⟩ i j hi hj
    obtain ⟨w1,m1,e1⟩ := mass_tests r w w' u u' i j hi hj
    obtain ⟨v1,m2,e2⟩ := mass_tests s v v' z z' i j hi hj
    refine ⟨⟨w1,v1⟩,⟨m1,m2⟩,?_⟩
    intro y
    simp only [g,e1,e2]
    ring
  constructor
  · intro d
    by_contra no
    have win (f) (h : C f) : ∃ y ∈ ground s, 0 ≤ g f y := by
      by_contra! k
      exact no ⟨f.1,f.2,h.1,h.2,k⟩
    obtain ⟨q,h,n,l⟩ := co.distribution _ ⟨⟨_,_⟩,a,b⟩ win
    refine d ⟨q,⟨⟨h,n⟩,?_⟩,?_⟩
    · intro v mv
      simpa [g,score] using l (_,v) ⟨a,mv⟩
    intro w mw
    simpa [mean,g,score] using l (w,_) ⟨mw,b⟩
  rintro ⟨w,v,m,h,d⟩ ⟨q,c,k⟩
  obtain ⟨i,hi,l⟩ := law_max c.toLaw (fun y => score r w y + score s v y) t
  rw [plus] at l
  exact (d i hi).not_ge ((add_nonneg (k w m) (c.safe v h)).trans l)

theorem Block.uniform (t : Table s) (h : Block r s) :
    ∃ w, Mass r w ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ p, Common s p →
      2 * mean (ground s) p (freq r w) + ε ≤ size w := by
  obtain ⟨w,v,m,n,d⟩ := h
  let f y := score r w y + score s v y
  obtain ⟨a,ha,k⟩ := exists_max_image _ f t.has_ground
  refine ⟨w,m,-f a,neg_pos.mpr (d a ha),?_⟩
  intro p c
  obtain ⟨y,hy,e⟩ := law_max c.toLaw f t
  have q := e.trans (k y hy)
  change mean (ground s) p (fun y => score r w y + score s v y) ≤ f a at q
  rw [plus,freq_mean r w c.toLaw] at q
  have g : 0 ≤ mean (ground s) p (score s v) := c.safe v n
  linarith only [q,g]
end
end Frankl.Joint
