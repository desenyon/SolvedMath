import Kit
/-! Realize weights 2^k by adjoining the subsets of an initial interval.
One interval is empty, so every auxiliary coordinate has a strict deficit. -/
open Finset
namespace Frankl
variable {X V : Type} [DecidableEq V] {r : X → Finset V} {k : X → ℕ}

abbrev Copies (k : X → ℕ) := (a : X) × ↥((range (k a)).powerset)

def expand (r : X → Finset V) (k : X → ℕ) (p : Copies k) : Finset (V ⊕ ℕ) :=
  ((r p.1).image Sum.inl) ∪ (p.2.val.image Sum.inr)

@[simp] theorem left_mem {p : Copies k} {v : V} :
    Sum.inl v ∈ expand r k p ↔ v ∈ r p.1 := by simp [expand]

@[simp] theorem right_mem {p : Copies k} {i : ℕ} :
    Sum.inr i ∈ expand r k p ↔ i ∈ p.2.val := by simp [expand]

theorem Table.expanded (t : Table r) (m : Rising r k) : Table (expand r k) := by
  constructor
  · rintro ⟨a,u⟩ ⟨b,v⟩ e
    have eq : a = b := t.inj (by
      ext y
      simpa only [left_mem] using
        (show Sum.inl y ∈ expand r k ⟨a,u⟩ ↔ Sum.inl y ∈ expand r k ⟨b,v⟩ by rw [e]))
    subst b
    have eqv : u = v := Subtype.ext (by
      ext i
      simpa only [right_mem] using
        (show Sum.inr i ∈ expand r k ⟨a,u⟩ ↔ Sum.inr i ∈ expand r k ⟨a,v⟩ by rw [e]))
    rw [eqv]
  · rintro ⟨a,u⟩ ⟨b,v⟩
    obtain ⟨c,e⟩ := t.join a b
    have ac : k a ≤ k c := m (by rw [e]; exact subset_union_left)
    have bc : k b ≤ k c := m (by rw [e]; exact subset_union_right)
    have h : u.val ∪ v.val ⊆ range (k c) :=
      union_subset ((mem_powerset.mp u.property).trans (range_mono ac))
        ((mem_powerset.mp v.property).trans (range_mono bc))
    refine ⟨⟨c,⟨_,mem_powerset.mpr h⟩⟩,?_⟩
    ext (y|i) <;> simp [e]
  · obtain ⟨a,y,h⟩ := t.live
    exact ⟨⟨a,⟨∅,mem_powerset.mpr (empty_subset _)⟩⟩,Sum.inl y,left_mem.mpr h⟩

theorem bits (n i : ℕ) : (∑ S ∈ (range n).powerset, sign i S) ≤ 0 := by
  let F := (range n).powerset
  have d : (hit F i).card ≤ (avoid F i).card := by
    apply card_le_card_of_injOn (fun S => S.erase i)
    · intro S h
      obtain ⟨hS,_⟩ := mem_hit.mp h
      exact mem_avoid.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans
        (mem_powerset.mp hS)),notMem_erase _ _⟩
    intro S h T g e
    simpa only [insert_erase (mem_hit.mp h).2,insert_erase (mem_hit.mp g).2] using
      congrArg (insert i) e
  rw [sum_sign]
  change 2 * ((hit F i).card : ℤ) - F.card ≤ 0
  have := split_count F i
  omega

theorem auxiliary [Fintype X] (r : X → Finset V) (z : ∃ a, k a = 0) (i : ℕ) :
    (∑ p : Copies k, sign (Sum.inr i) (expand r k p)) < 0 := by
  have e (p : Copies k) : sign (Sum.inr i) (expand r k p) = sign i p.2.val := by
    simp [sign]
  simp only [e,Fintype.sum_sigma]
  apply sum_neg' 
  · intro a _
    exact (sum_coe_sort _ (sign i)).trans_le (bits _ _)
  obtain ⟨a,h⟩ := z
  refine ⟨a,mem_univ _,?_⟩
  rw [sum_coe_sort _ (sign i),h]
  simp [sign]

theorem dyadic [Fintype X] (hf : Conjecture) (t : Table r) (m : Rising r k)
    (z : ∃ a, k a = 0) :
    ∃ y, 0 ≤ ∑ a, (2:ℤ)^(k a) * sign y (r a) := by
  obtain ⟨y|i,h⟩ := (t.expanded m).abundant hf
  · refine ⟨y,?_⟩
    have e (p : Copies k) : sign (Sum.inl y) (expand r k p) = sign y (r p.1) := by
      simp [sign]
    simpa only [e,Fintype.sum_sigma,sum_const,card_univ,Fintype.card_coe,
      card_powerset,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using h
  exact False.elim ((auxiliary r z i).not_ge h)
end Frankl
