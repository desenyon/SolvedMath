import Frankl.Base
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A finite family indexed by distinct rows. -/
open Finset
namespace Frankl
variable {X V : Type} [DecidableEq V]

structure Table (r : X → Finset V) : Prop where
  inj : Function.Injective r
  join : ∀ a b, ∃ c, r c = r a ∪ r b
  live : ∃ a y, y ∈ r a

def Rising (r : X → Finset V) (w : X → ℕ) : Prop :=
  ∀ ⦃a b⦄, r a ⊆ r b → w a ≤ w b

def sign (y : V) (S : Finset V) : ℤ := if y ∈ S then 1 else -1

theorem sum_sign (F : Finset (Finset V)) (y : V) :
    ∑ S ∈ F, sign y S = 2 * ((hit F y).card : ℤ) - F.card := by
  have e : ∀ S, sign y S = 2 * (if y ∈ S then (1:ℤ) else 0) - 1 := by
    intro S
    unfold sign
    split <;> decide
  simp only [e,sum_sub_distrib,← mul_sum,sum_boole,hit,sum_const,nsmul_eq_mul,mul_one]

theorem Table.abundant {r : X → Finset V} [Fintype X] (t : Table r)
    (hf : Conjecture) : ∃ y, 0 ≤ ∑ a, sign y (r a) := by
  have hc : Closed (univ.image r) := by
    intro A ha B hb
    obtain ⟨a,_,rfl⟩ := mem_image.mp ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp hb
    obtain ⟨c,hc⟩ := t.join a b
    exact mem_image.mpr ⟨c,mem_univ _,hc⟩
  obtain ⟨a,z,hz⟩ := t.live
  obtain ⟨y,_,h⟩ := hf V _ hc ⟨r a,mem_image_of_mem _ (mem_univ _),z,hz⟩
  refine ⟨y,?_⟩
  have e := sum_sign (univ.image r) y
  rw [sum_image t.inj.injOn] at e
  omega

def Weighted : Prop :=
  ∀ (V X : Type) [DecidableEq V] [Fintype X] (r : X → Finset V) (w : X → ℕ),
    Table r → Rising r w → (∀ a, 0 < w a) →
    ∃ y, 0 ≤ ∑ a, (w a : ℤ) * sign y (r a)
end Frankl
