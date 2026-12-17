import Descent.Degree

/-! Taking the first predecessor moves the neutral set to the
predecessors and the successors to the neutral set. Applying the
operation three times produces the first successor. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Wheel
noncomputable section
variable {V : Type*} [Fintype V] {T : Finset V} {r : V → V → Prop}
  {x p : V} (h : Wheel r T)
include h

theorem first_shift (hx : x ∈ T) (hp : First r (leftRows r T x) p) :
    leftRows r T p = absent r T x := by
  obtain ⟨hpt,epx⟩ := mem_left.mp hp.1
  ext u
  constructor
  · intro hu
    obtain ⟨hut,eup⟩ := mem_left.mp hu
    have hne : ¬r u x := fun e => h.hr.asymmetric eup
      (hp.2 u (mem_left.mpr ⟨hut,e⟩) (different h.hr eup))
    exact mem_absent.mpr ⟨hut,(two_steps h.hr h.ht eup epx).resolve_left hne⟩
  intro hu
  obtain ⟨hut,hux⟩ := mem_absent.mp hu
  obtain ⟨v,hv,euv,evx⟩ := h.via u hut x hx hux
  refine mem_left.mpr ⟨hut,?_⟩
  by_cases he : v = p
  · exact he ▸ euv
  have epv := hp.2 v (mem_left.mpr ⟨hv,evx⟩) he
  have hne : u ≠ p := by rintro rfl; exact (mem_neutral.mp hux).2.1 epx
  refine (h.before v hv u (mem_left.mpr ⟨hut,euv⟩) p (mem_left.mpr ⟨hpt,epv⟩) hne).resolve_right ?_
  intro epu
  obtain ⟨hxu,h₁,h₂⟩ := mem_neutral.mp hux
  exact (h.after p hpt u (mem_right.mpr ⟨hut,epu⟩) x (mem_right.mpr ⟨hx,epx⟩) hxu.symm).elim h₁ h₂

theorem equal_parts (hx : x ∈ T) : (absent r T x).card = (rightRows r T x).card := by
  obtain ⟨p,hp⟩ := h.source hx
  have hpt := (mem_left.mp hp.1).1
  rw [← h.first_shift hx hp,h.regular hpt,h.out_eq hpt hx]

theorem order (hx : x ∈ T) : T.card = 3 * (rightRows r T x).card + 1 := by
  have := split_rows h.hr hx
  rw [h.regular hx,h.equal_parts hx] at this
  omega

theorem second_shift (hx : x ∈ T) (hp : First r (leftRows r T x) p) :
    absent r T p = rightRows r T x := by
  classical
  obtain ⟨hpt,epx⟩ := mem_left.mp hp.1
  symm
  apply eq_of_subset_of_card_le
  · intro u hu
    obtain ⟨hut,exu⟩ := mem_right.mp hu
    have hn : ¬r p u := by
      intro e
      have hu' : u ∈ rightRows r T p := mem_right.mpr ⟨hut,e⟩
      rw [h.exchange hx hp] at hu'
      have hm := (mem_insert.mp hu').resolve_left (different h.hr exu).symm
      exact h.hr.asymmetric exu (mem_left.mp (mem_erase.mp hm).2).2
    exact mem_absent.mpr ⟨hut,neutral_swap ((two_steps h.hr h.ht epx exu).resolve_left hn)⟩
  rw [h.equal_parts hpt,h.out_eq hpt hx]

end
end Triangle.Wheel
