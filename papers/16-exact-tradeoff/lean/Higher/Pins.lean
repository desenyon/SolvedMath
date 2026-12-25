module
public import Higher.Code
public import Mathlib.Data.Fintype.Sum

@[expose] public section
namespace Higher
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

def point (s : Finset V) (i : V) := decide (i ∈ s)

omit [Fintype V] in
theorem mono_point (t s : Finset V) :
    mon t (point s) = if t ⊆ s then 1 else 0 := by
  simp [mon,point,bit,prod_boole,Finset.subset_iff]

theorem isolate (c : Coeff V) (s : Finset V)
    (h : ∀ t, t ⊂ s → val c (point t) = 0) : val c (point s) = c s := by
  induction s using strongInductionOn with
  | _ s ih =>
    unfold val
    rw [sum_eq_single_of_mem s (mem_univ _)]
    · simp [mono_point]
    intro t _ ht
    rw [mono_point]
    by_cases hts : t ⊆ s
    · have h' : t ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨hts,ht⟩
      have hc := ih t h' (fun u hu => h u (hu.trans h'))
      rw [← hc,h t h',zero_mul]
    · rw [ite_eq_right hts,mul_zero]

def pin (s : Finset V) (p : (V → Bool) → ℤ) (x : V → Bool) :=
  p x + (-(p (fun _ => false))) * mon ∅ x + (p (fun _ => false)) * mon s x

theorem Realized.pin {d : ℕ} {p : (V → Bool) → ℤ} {s : Finset V}
    (hp : Realized d p) (hs : s.card = d) : Realized d (Higher.pin s p) :=
  (hp.add (Realized.term ∅ (by simp) _)).add (Realized.term s hs.le _)

omit [Fintype V] [DecidableEq V] in
theorem pin_full (s : Finset V) (p : (V → Bool) → ℤ)
    (x : V → Bool) (hx : ∀ i ∈ s, x i = true) : pin s p x = p x := by
  have h : mon s x = 1 := prod_eq_one (fun i hi => by simp [bit,hx i hi])
  rw [pin,h]
  simp [mon]

end Higher
