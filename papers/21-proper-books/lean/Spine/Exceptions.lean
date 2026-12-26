module
public import Spine.Cuts
public import Spine.Medium

@[expose] public section
namespace Spine

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def Feasible (d n m y : ℕ) : Prop :=
  m ≤ 2*y ∧ (d+2)*y ≤ n-m ∧ 0 < gain d m + gain d y + gain (d+1) (n-m-y)

instance (d n m y : ℕ) : Decidable (Feasible d n m y) := by unfold Feasible; infer_instance

theorem size_three : ∀ e : Fin 4, ∀ m : Fin 10,
    6 ≤ m.val → 4*m.val ≤ 33+e.val →
    0 < gain 2 m.val + gain 3 (33+e.val-m.val) →
    24 < 33+e.val-m.val ∧ ∀ y : Fin 10, ¬ Feasible 2 (33+e.val) m.val y.val :=
  by decide +kernel

theorem size_four : ∀ e : Fin 9, ∀ m : Fin 60,
    33 ≤ m.val → 5*m.val ≤ 289+e.val →
    0 < gain 3 m.val + gain 4 (289+e.val-m.val) →
    (5 ≤ e.val ∧ 54 ≤ m.val) ∨
    (240 < 289+e.val-m.val ∧ ∀ y : Fin 60, ¬ Feasible 3 (289+e.val) m.val y.val) :=
  by decide +kernel

theorem fourth_slice {x : ℕ} (hl : 54 ≤ x) (hu : x ≤ 81) : 3 * gain 3 x ≤ 2*(x:ℤ)-80 := by
  have h : ∀ i : Fin 28, 3*gain 3 (54+i.val) ≤ 2*((54:ℤ)+i.val)-80 := by decide +kernel
  have g := h ⟨x-54,by omega⟩
  dsimp only at g
  rw [Nat.add_sub_of_le hl] at g
  omega

theorem scalar {d e m : ℕ} (hd : 2 ≤ d) (he : e < d^2)
    (hm : threshold d ≤ m) (hu : (d+2)*m ≤ threshold (d+1)+e)
    (hbad : 0 < gain d m + gain (d+1) (threshold (d+1)+e-m)) :
    (d=3 ∧ 5 ≤ e ∧ 54 ≤ m) ∨
    ((d+1)^(d+1) < threshold (d+1)+e-m+(d+1)^(d-1) ∧
      ∀ y, ¬ Feasible d (threshold (d+1)+e) m y) := by
  by_cases h : d=2
  · subst d
    rw [show threshold 2=6 by decide] at hm
    rw [show threshold (2+1)=33 by decide] at hu hbad ⊢
    have g := size_three ⟨e,he⟩ ⟨m,by omega⟩ hm hu hbad
    dsimp only at g
    right
    refine ⟨by omega,?_⟩
    intro y hy
    exact g.2 ⟨y,by have := hy.2.1; omega⟩ hy
  by_cases g : d=3
  · subst d
    rw [show threshold 3=33 by decide] at hm
    rw [show threshold (3+1)=289 by decide] at hu hbad ⊢
    have w := size_four ⟨e,he⟩ ⟨m,by omega⟩ hm hu hbad
    dsimp only at w
    rcases w with h1|h2
    · exact .inl ⟨rfl,h1⟩
    right
    refine ⟨by omega,?_⟩
    intro y hy
    exact h2.2 ⟨y,by have := hy.2.1; omega⟩ hy
  right
  obtain ⟨A,hw⟩ := window_exists d (by omega)
  rw [threshold,pow_succ' (d+1),add_assoc] at hu hbad ⊢
  have hcut := cut_size hd rfl rfl hw he rfl hu hbad
  have hf := (hw e he).2.1
  refine ⟨by omega,?_⟩
  intro y hy
  exact (cut_again hd rfl rfl hw he rfl hm hcut hy.1 hy.2.1).not_gt hy.2.2
