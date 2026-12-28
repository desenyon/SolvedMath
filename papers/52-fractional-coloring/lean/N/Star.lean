module
public import N.Rows

@[expose] public section
noncomputable section
namespace Lift

abbrev Pattern := Fin 3 → Bool
def parity (t : Pattern) : F := ∑ i, bit (t i)

theorem twice : ∀ a : F, a + a = 0 := by decide

theorem eq_of_zero (a b : F) (h : a + b = 0) : a = b :=
  add_right_cancel (h.trans (twice b).symm)

variable {m : Bool} {g : Row}

theorem proj.pairs (h : proj m g) (i : Fin 3) :
    pair g i = if m then 0 else ones g := eq_of_zero _ _ (h i)

theorem proj.last (h : proj m g) : cost m g = ones g := by
  unfold cost
  split
  · rfl
  next u =>
    simp only [Fin.sum_univ_three,h.pairs,ite_eq_right u,twice,zero_add]

theorem proj.zero (h : proj m g) (t : Pattern) (ht : parity t = 0)
    (z : ∀ i, g (i,!t i) = 0) : g = 0 := by
  have a : ∀ i, g (i,true) = bit (t i) * (if m then 0 else ones g) := by
    intro i
    have p := h.pairs i
    have q := z i
    cases u : t i
    · simpa [bit,u] using q
    · simp [u] at q
      simpa [pair,q,bit] using p
  have e : ones g = 0 := by
    calc
      ones g = ∑ i, bit (t i) * (if m then 0 else ones g) := Finset.sum_congr rfl fun i _ => a i
      _ = parity t * (if m then 0 else ones g) := (Finset.sum_mul ..).symm
      _ = 0 := by rw [ht,zero_mul]
  funext ⟨i,s⟩
  have p := h.pairs i
  have q := a i
  simp [e] at q
  cases s
  · simpa [pair,q,e] using p
  exact q

theorem proj.oneExtra (h : proj m g) (t : Pattern) (j : Fin 3)
    (z : ∀ i, i ≠ j → g (i,!t i) = 0) (c : cost m g = 0) : g = 0 := by
  rw [h.last] at c
  have p (i : Fin 3) : g (i,true) = g (i,false) :=
    eq_of_zero _ _ (by simpa [pair,c] using h.pairs i)
  have q : ∀ i, i ≠ j → g (i,true) = 0 := by
    intro i u
    have a := z i u
    cases v : t i <;> simpa [v,p] using a
  have e : g (j,true) = 0 := by
    unfold ones at c
    rw [Finset.sum_eq_single j (fun i _ => q i) (by simp)] at c
    exact c
  funext ⟨i,s⟩
  have r : g (i,true) = 0 := by by_cases u : i = j; exact u ▸ e; exact q i u
  cases s
  · exact (p i).symm.trans r
  exact r
