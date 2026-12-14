import Stars.Average

/-! Simple undirected graphs, represented by a finite edge index type and
one ordered list of distinct endpoints per edge. Edge orientation is arbitrary. -/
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
def core (s : Finset E) := s.filter fun e =>
  (G.inc s (G.a e)).card = 3 ∧ (G.inc s (G.b e)).card = 3
def coeff (s : Finset E) (i : V) : ℝ := if (G.inc s i).card = 3 then 3/4 else 1
def good (s : Finset E) (x : E → Bool) :=
  (s.filter (fun e => x e = true)).card ≤ 2 ∧ (s.filter (fun e => x e = false)).card ≤ 2
instance (s : Finset E) (x : E → Bool) : Decidable (good s x) := by unfold good; infer_instance

lemma split_card (s : Finset E) (x : E → Bool) :
    (s.filter (fun e => x e = true)).card + (s.filter (fun e => x e = false)).card = s.card := by
  simpa using (filter_card_add_filter_neg_card_eq_card (s := s) fun e => x e = true)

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

lemma core_empty (s : Finset E) (i : V) (h : (G.inc s i).card ≠ 3) :
    G.nb (G.core s) i = ∅ := by
  rw [nb,show G.inc (G.core s) i = ∅ from ?_,image_empty]
  ext e; simp; intro he
  obtain ⟨m, rfl|rfl⟩ := mem_filter.mp he
  · exact h (mem_filter.mp m).2.1
  · exact h (mem_filter.mp m).2.2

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

theorem hand (s : Finset E) :
    ((2:ℝ)^s.card)^6 = ∏ i, (2:ℝ)^(3*(G.inc s i).card) := by
  have h := G.incidence s (fun _ _ => (2:ℝ)^3)
  simp only [prod_const, ← pow_mul, ← pow_add] at h
  rw [h,← pow_mul,Nat.mul_comm s.card]
end Host
end Stars
