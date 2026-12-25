module

public import Weight.Step

@[expose] public section
noncomputable section
namespace Weight
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {d : ℕ}

def bit (v : Bool) : ℝ := if v then 1 else 0

def mon (s : Finset V) (x : V → Bool) : ℝ := ∏ v ∈ s, bit (x v)

def mons (V : Type) [DecidableEq V] [Fintype V] (d : ℕ) : Finset (Finset V) :=
  univ.filter fun s => s.card ≤ d

@[simp] theorem mem_mons (s : Finset V) : s ∈ mons V d ↔ s.card ≤ d := by simp [mons]

abbrev Idx (V : Type) [DecidableEq V] [Fintype V] (d : ℕ) := ↥(mons V d)

def eval (V : Type) [DecidableEq V] [Fintype V] (d : ℕ) :
    (Idx V d → ℝ) →ₗ[ℝ] ((V → Bool) → ℝ) where
  toFun c x := ∑ i, c i * mon i.val x
  map_add' c e := by ext; simp [add_mul,sum_add_distrib]
  map_smul' a c := by ext; simp [mul_sum,mul_assoc]

def Poly (V : Type) [DecidableEq V] [Fintype V] (d : ℕ) :=
  LinearMap.range (eval V d)

theorem mon_mem {s : Finset V} (hc : s.card ≤ d) : mon s ∈ Poly V d := by
  let u : Idx V d := ⟨s,(mem_mons _).mpr hc⟩
  refine ⟨fun i => if i = u then 1 else 0,?_⟩
  ext x
  simp [eval,ite_mul,u]

def pt (s : Finset V) (v : V) : Bool := decide (v ∈ s)

omit [Fintype V] in
theorem pt_inj : Function.Injective (pt (V:=V)) := by
  intro s t h
  ext v
  simpa [pt] using congrFun h v

omit [Fintype V] in
theorem mon_pt (s t : Finset V) : mon s (pt t) = if s ⊆ t then 1 else 0 := by
  simp [mon,bit,pt,prod_boole,Finset.subset_iff]

theorem free_points {s : Finset (Finset V)} (hs : s ⊆ mons V d) :
    Free (Poly V d) (s.image pt) := by
  induction s using strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hne
    · simpa using free_empty (Poly V d)
    obtain ⟨t,ht,hmax⟩ := exists_max_image s Finset.card hne
    have he := ih (s.erase t) (erase_ssubset ht) ((erase_subset _ _).trans hs)
    have h0 : ∀ z ∈ (s.erase t).image pt, mon t z = 0 := by
      intro z hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      obtain ⟨hn,hu'⟩ := mem_erase.mp hu
      rw [mon_pt,ite_eq_right]
      exact fun h => hn (eq_of_subset_of_card_le h (hmax u hu')).symm
    have hh := he.add_sample (mon_mem (mem_mons t |>.mp (hs ht))) h0
      (x := pt t) (by simp [mon_pt])
    rwa [← image_insert,insert_erase ht] at hh

/-- A full set of interpolation points with a large response elsewhere. -/
def Amplifies {X : Type} (P : Submodule ℝ (X → ℝ)) (N : ℕ) (L : ℝ) : Prop :=
  ∃ (s : Finset X) (z x : X) (q : X → ℝ), s.card = N ∧ Free P s ∧ z ∈ s ∧
    q ∈ P ∧ q z = 1 ∧ (∀ y ∈ s, y ≠ z → q y = 0) ∧ L ≤ |q x|

end Weight
