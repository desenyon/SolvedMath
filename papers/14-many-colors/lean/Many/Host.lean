import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/- Adapted from the graph library of SolvedMath, commit f21b989. See SOURCES.md. -/
noncomputable section
namespace Stars
open Finset
variable {V E : Type} [DecidableEq V]
structure Host (V E : Type) where
  a : E → V
  b : E → V
  loopless : ∀ e, a e ≠ b e
  simple : ∀ e f, ({a e, b e} : Set V) = {a f, b f} → e = f

namespace Host
variable (G : Host V E)
def inc (s : Finset E) (i : V) := s.filter (fun e => i = G.a e ∨ i = G.b e)
def other (i : V) (e : E) := if i = G.a e then G.b e else G.a e
def nb (s : Finset E) (i : V) := (G.inc s i).image (G.other i)
lemma ends (s : Finset E) (i : V) (e : E) (h : e ∈ G.inc s i) :
    ({G.a e, G.b e} : Set V) = {i,G.other i e} := by
  rcases (mem_filter.mp h).2 with rfl|rfl
  · simp [other]
  · simp [other, (G.loopless e).symm,Set.pair_comm]

lemma neigh_symm (s : Finset E) (i j : V) (h : i ∈ G.nb s j) : j ∈ G.nb s i := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp h
  rcases mem_filter.mp he with ⟨hs,rfl|rfl⟩
  · exact mem_image.mpr ⟨e,by simp [inc,hs,other],by simp [other,(G.loopless e).symm]⟩
  · exact mem_image.mpr ⟨e,by simp [inc,hs,other,(G.loopless e).symm],
      by simp [other,(G.loopless e).symm]⟩

lemma sub_inc {s t : Finset E} (hst : s ⊆ t) (i : V) : G.inc s i ⊆ G.inc t i :=
  filter_subset_filter _ hst
lemma nb_le (s : Finset E) (i : V) : (G.nb s i).card ≤ (G.inc s i).card := card_image_le
variable [Fintype V]
theorem incidence {M : Type} [CommMonoid M] (s : Finset E) (f : V → E → M) :
    (∏ i, ∏ e ∈ G.inc s i, f i e) = ∏ e ∈ s, f (G.a e) e * f (G.b e) e := by
  simp only [inc,prod_filter]
  rw [prod_comm]; apply prod_congr rfl; intro e _
  have p (i : V) :
      (if i = G.a e ∨ i = G.b e then f i e else 1) =
      (if i = G.a e then f i e else 1) * (if i = G.b e then f i e else 1) := by
    by_cases h : i = G.a e
    · simp [h, G.loopless e]
    · simp [h]
  simp_rw [p]
  rw [prod_mul_distrib, Fintype.prod_ite_eq',Fintype.prod_ite_eq']
end Host
end Stars
namespace Stars.Host
open Finset
variable {V E U D : Type} (G : Host V E) (H : Host U D)

def join : Host (V ⊕ U) (E ⊕ D) where
  a := Sum.map G.a H.a
  b := Sum.map G.b H.b
  loopless e := by cases e <;> simp [G.loopless,H.loopless]
  simple e f h := by
    have a := fun i : V => Set.ext_iff.mp h (Sum.inl i)
    have b := fun j : U => Set.ext_iff.mp h (Sum.inr j)
    cases e with
    | inl e =>
      cases f with
      | inl f =>
        exact congrArg Sum.inl (G.simple e f (by ext i;simpa using a i))
      | inr f => simpa using a (G.a e)
    | inr e =>
      cases f with
      | inl f => simpa using b (H.a e)
      | inr f =>
        exact congrArg Sum.inr (H.simple e f (by ext i;simpa using b i))
end Stars.Host
namespace Four
open Stars Finset
variable {E V : Type} [Fintype V] [DecidableEq V]
lemma hand (G : Host V E) (u : Finset E) :
    ∑ i, (G.inc u i).card = 2 * u.card := by
  have z := G.incidence u (fun _ _ => (2:ℕ))
  simp only [prod_const,prod_pow_eq_pow_sum,← pow_two,← pow_mul] at z
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) z
end Four
