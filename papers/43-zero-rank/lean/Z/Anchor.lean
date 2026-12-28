module
public import Z.Phase

@[expose] public section
noncomputable section
namespace Vanish
open Equiv Finset
variable {m k : ℕ}

def bottom : Idx m k → Prop
  | .inl _ => False
  | .inr _ => True

def lone (k : ℕ) (j : Singles m) : Idx m k := .inr (.inr (.inl j))
def chosen (σ : Perm (Idx m k)) (j : Singles m) := bottom (σ (lone k j))

def Cut (σ : Perm (Idx m k)) (s : Fin m) :=
  (∀ j, chosen σ j → s.val ≤ j.val) ∧ (∀ j : Singles m, j.val=s.val → chosen σ j)

variable [NeZero m]

theorem cut_exists (σ : Perm (Idx m k)) : ∃ s, Cut σ s := by
  classical
  have hm := NeZero.pos m
  let V := univ.filter (chosen σ)
  by_cases h : V.Nonempty
  · let i := V.min' h
    refine ⟨⟨i.val,by unfold Singles at i; omega⟩,fun j hj => min'_le V j (by simp [V,hj]),?_⟩
    intro j e
    have he : j=i := Fin.ext e
    rw [he]
    exact (mem_filter.mp (min'_mem V h)).2
  · refine ⟨⟨m-1,by omega⟩,fun j hj => (h ⟨j,by simp [V,hj]⟩).elim,?_⟩
    intro j e
    unfold Singles at j
    simp only at e
    omega

def anchor (σ : Perm (Idx m k)) := (cut_exists σ).choose

theorem cut_anchor (σ : Perm (Idx m k)) : Cut σ (anchor σ) := (cut_exists σ).choose_spec

def shiftMatch (s : Fin m) (σ : Perm (Idx m k)) :=
  (turnRow s k) * σ * (turnCol s k)⁻¹

theorem shift_apply (s : Fin m) (σ : Perm (Idx m k)) (j : Idx m k) :
    shiftMatch s σ (turnCol s k j) = turnRow s k (σ j) := by
  simp [shiftMatch,Perm.mul_apply]

theorem chosen_turn (s : Fin m) (σ : Perm (Idx m k)) (j : Singles m) :
    chosen (shiftMatch s σ) (singlePerm s j) ↔ chosen σ j := by
  change bottom (shiftMatch s σ (turnCol s k (lone k j))) ↔ bottom (σ (lone k j))
  rw [shift_apply]
  cases σ (lone k j) <;> rfl

theorem last_chosen {s : Fin m} {σ : Perm (Idx m k)} (h : Cut σ s)
    (j : Singles m) (hj : chosen (shiftMatch s σ) j) :
    j.val+s.val+2 ≤ m := by
  obtain ⟨i,rfl⟩ := (singlePerm s).surjective j
  have := h.1 _ ((chosen_turn _ _ _).mp hj)
  change (singletonTurn s i).val + _ + 2 ≤ _
  simp only [singletonTurn]
  unfold Singles at *
  split_ifs <;> omega

theorem recover {s t : Fin m} {σ τ : Perm (Idx m k)} (h : Cut σ s) (g : Cut τ t)
    (e : shiftMatch s σ = shiftMatch t τ) : t.val ≤ s.val := by
  by_contra! ht
  let i : Singles m := ⟨s.val, by omega⟩
  have hi := (chosen_turn s σ i).mpr (h.2 i rfl)
  rw [e] at hi
  have hl := last_chosen g _ hi
  change (singletonTurn s i).val+t.val+2 ≤ _ at hl
  simp [singletonTurn,i] at hl
  omega

def successor (σ : Perm (Idx m k)) := shiftMatch (anchor σ) σ

theorem successor_inj : Function.Injective (successor (m:=m) (k:=k)) := by
  intro σ τ he
  have ha : anchor σ = anchor τ :=
    Fin.ext (le_antisymm (recover (cut_anchor τ) (cut_anchor σ) he.symm)
      (recover (cut_anchor σ) (cut_anchor τ) he))
  unfold successor shiftMatch at he
  rw [ha] at he
  exact mul_left_cancel (mul_right_cancel he)
