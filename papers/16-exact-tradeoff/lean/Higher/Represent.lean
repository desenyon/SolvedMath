module
public import Higher.Word

@[expose] public section
namespace Higher
open Finset
variable {V I : Type} [Fintype V] [DecidableEq V] {d : ℕ}

def Realized (d : ℕ) (p : (V → Bool) → ℤ) : Prop :=
  ∃ c : Coeff V, Bounded d c ∧ ∀ x, val c x = p x

theorem Realized.term (s : Finset V) (h : s.card ≤ d) (a : ℤ) :
    Realized d (fun x => a * mon s x) := by
  refine ⟨fun t => if t = s then a else 0,?_,?_⟩
  · intro t ht
    exact ite_eq_right (by rintro rfl;omega)
  intro x
  simp [val,ite_mul]

theorem Realized.sum (s : Finset I) {p : I → (V → Bool) → ℤ}
    (h : ∀ i, Realized d (p i)) : Realized d (fun x => ∑ i ∈ s, p i x) := by
  choose c hc ec using h
  refine ⟨fun t => ∑ i ∈ s, c i t,?_,?_⟩
  · intro t ht
    exact sum_eq_zero fun i _ => hc i t ht
  intro x
  simp only [val,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => ec i x

theorem Realized.add {p q : (V → Bool) → ℤ} (h : Realized d p) (k : Realized d q) :
    Realized d (fun x => p x + q x) := by
  obtain ⟨c,hc,ec⟩ := h
  obtain ⟨b,hb,eb⟩ := k
  refine ⟨fun t => c t + b t,?_,?_⟩
  · intro t ht
    simp only [hc t ht,hb t ht,add_zero]
  intro x
  simp only [← ec,← eb]
  simp only [val,add_mul,sum_add_distrib]

theorem Realized.switch (a : ℤ) (i : V) (hd : 0 < d) :
    Realized d (fun x => a * (1 - bit (x i))) := by
  have h := (Realized.term (∅ : Finset V) (by simp : (∅ : Finset V).card ≤ d) a).add
    (Realized.term {i} (by simpa) (-a))
  simpa [mon,mul_add,sub_eq_add_neg] using h

end Higher
