module
public import Spine.Window

@[expose] public section
namespace Spine

set_option maxRecDepth 10000
set_option maxHeartbeats 900000

theorem five_table : ∀ i : Fin 69, 5*gain 4 (289+i.val) ≤ 106 := by decide +kernel

theorem five_pair : ∀ h : Fin 73, ∀ e : Fin 16,
    gain 4 (342+h.val+e.val) + gain 4 (572-h.val) ≤ 125 := by decide +kernel

theorem five_window : Window 4 53 := by
  intro e he
  rw [show threshold 4 = 289 by decide]
  norm_num at he ⊢
  refine ⟨by omega,by omega,by omega,?_,?_⟩
  · intro x hl hu
    have h := five_table ⟨x-289,by omega⟩
    simpa only [Nat.add_sub_of_le hl] using h
  · intro h hl hu
    have g := five_pair ⟨h-53,by omega⟩ ⟨e,he⟩
    dsimp only at g
    rwa [show 289+e+h = 342+(h-53)+e by omega,show 625-h=572-(h-53) by omega]

theorem six_table : ∀ i : Fin 1321, 6 * gain 5 (3414+i.val) ≤ 2*(max (619:ℤ) ((i.val:ℤ)-24)) :=
  by decide +kernel

theorem six_window : Window 5 619 := by
  intro e he
  rw [show threshold 5 = 3414 by decide]
  norm_num at he ⊢
  refine ⟨by omega,by omega,by omega,?_,?_⟩
  · intro x hl hu
    have h := six_table ⟨x-3414,by omega⟩
    dsimp only at h
    rw [Nat.add_sub_of_le hl] at h
    omega
  · intro h hl hu
    have g := six_table ⟨e+h,by omega⟩
    have j := gain_near (d:=5) (by decide) (t:=h) hu
    norm_num at g j
    rw [add_assoc]
    omega

theorem window_exists (d : ℕ) (hd : 4 ≤ d) : ∃ A, Window d A := by
  by_cases h : d=4
  · subst d; exact ⟨_,five_window⟩
  by_cases h' : d=5
  · subst d; exact ⟨_,six_window⟩
  exact ⟨_,large_window (by omega)⟩
