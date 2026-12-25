module
public import Extreme.Gray
public import Extreme.Triangle
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Sum

@[expose] public section
noncomputable section
namespace Extreme
open Finset
variable {B m k : ℕ}

structure Alphabet (k B : ℕ) where
  digits : ZMod B ↪ Finset (Fin (2*k))
  size : ∀ a, (digits a).card = k

theorem alphabet (k : ℕ) : Nonempty (Alphabet k k.centralBinom) := by
  let : NeZero k.centralBinom := ⟨(Nat.centralBinom_pos k).ne'⟩
  let s := powersetCard k (univ : Finset (Fin (2*k)))
  let e : ZMod k.centralBinom ≃ ↥s := Fintype.equivOfCardEq (by
    rw [ZMod.card,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
    rfl)
  exact ⟨⟨⟨fun i => (e i).val,fun _ _ h => e.injective (Subtype.ext h)⟩,
    fun i => (mem_powersetCard.mp (e i).property).2⟩⟩

abbrev Data (k m : ℕ) := Fin m × Fin (2*k)
abbrev Tag (B : ℕ) := ZMod B ⊕ Bool
abbrev Var (k B m : ℕ) := Data k m ⊕ Tag B

namespace Alphabet
variable (A : Alphabet k B)
def addr (m t : ℕ) : Finset (Data k m) :=
  univ.biUnion fun i : Fin m => (A.digits (word B m t i)).image (fun a => (i,a))

theorem mem {i : Fin m} {j : Fin (2*k)} {t : ℕ} :
    (i,j) ∈ A.addr m t ↔ j ∈ A.digits (word B m t i) := by
  simp [addr]

theorem card (m t : ℕ) : (A.addr m t).card = m*k := by
  unfold addr
  rw [card_biUnion]
  · have hi (i : Fin m) : Function.Injective (fun a : Fin (2*k) => (i,a)) :=
      fun _ _ h => congrArg Prod.snd h
    simp [card_image_of_injective _ (hi _),A.size]
  intro i _ j _ hn
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  obtain ⟨b,_,hb⟩ := mem_image.mp hy
  exact hn (congrArg Prod.fst hb.symm)

theorem letter {a b : ZMod B} (h : A.digits a ⊆ A.digits b) : a = b :=
  A.digits.injective (eq_of_subset_of_card_le h (by rw [A.size,A.size]))

theorem single (hb : 0 < B) {t u : ℕ} (ht : t < B^m) (hu : u < B^m)
    (h : A.addr m u ⊆ A.addr m t) : u = t := by
  apply unique hb hu ht
  funext j
  exact A.letter (fun _ hj => A.mem.mp (h (A.mem.mpr hj)))

theorem pair (hb : 0 < B) {t u : ℕ} (ht : t+1 < B^m) (hu : u < B^m)
    (h : A.addr m u ⊆ A.addr m t ∪ A.addr m (t+1)) :
    ((u:ZMod B) = t → u = t) ∧ ((u:ZMod B) = ↑(t+1:ℕ) → u = t+1) := by
  obtain ⟨i,hi⟩ := one_change B m t
  have he (j : Fin m) (hj : j.val ≠ i) : word B m u j = word B m t j := by
    apply A.letter
    intro x hx
    have hh := mem_union.mp (h (A.mem.mpr hx))
    simpa only [A.mem,← hi j hj,or_self] using hh
  exact ⟨fun hc => on_line hb (by omega) hu hc i he,
    fun hc => on_line hb ht hu hc i (fun j hj => (he j hj).trans (hi j hj))⟩

end Alphabet
end Extreme
