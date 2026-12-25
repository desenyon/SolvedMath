module
public import Higher.Obstruction
public import Higher.Represent
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
namespace Higher
open Finset
variable {b d L : ℕ}

structure Book (b d L : ℕ) where
  support : Fin L ↪ Finset (Fin b)
  width : ∀ i, (support i).card = d

theorem book (b d : ℕ) : Nonempty (Book b d (b.choose d)) := by
  let s := powersetCard d (univ : Finset (Fin b))
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥s = b.choose d by simp [s])).symm
  exact ⟨⟨⟨fun i => (e i).val,fun _ _ h => e.injective (Subtype.ext h)⟩,
    fun i => (mem_powersetCard.mp (e i).property).2⟩⟩

namespace Book
variable (B : Book b d L)

def data : Letter → Finset (Fin b)
  | none => ∅
  | some i => if h : i < L then B.support ⟨i,h⟩ else ∅

def code (a : Letter) : Option (Fin b) → Bool
  | none => match a with
    | none => true
    | some i => decide (i < L)
  | some j => decide (j ∈ B.data a)

theorem last (k : Option (Fin b)) : B.code (some L) k = false := by
  cases k <;> simp [code,data]

theorem same (i j : Fin L) : B.support i ⊆ B.support j ↔ i = j := by
  constructor
  · intro h
    exact B.support.injective (eq_of_subset_of_card_le h (by rw [B.width,B.width]))
  · rintro rfl
    exact Subset.rfl

theorem empty (hd : 0 < d) (i : Fin L) : ¬ B.support i ⊆ ∅ := by
  intro h
  have := card_le_card h
  rw [B.width,card_empty] at this
  omega

def read (x : Option (Fin b) → Bool) : ℤ :=
  (-2:ℤ)^L * (1 - bit (x none)) +
    ∑ i : Fin L, (-2:ℤ)^i.val * ∏ j ∈ B.support i, bit (x (some j))

theorem decode (hd : 0 < d) (a : Letter) : B.read (B.code a) = score L a := by
  have he (i : Fin L) :
      (∏ j ∈ B.support i, bit (B.code a (some j))) =
        if B.support i ⊆ B.data a then (1:ℤ) else 0 := by
    simp [bit,code,prod_boole,Finset.subset_iff]
  unfold read
  simp only [he]
  cases a with
  | none => simp [code,data,bit,score,B.empty hd]
  | some j =>
    by_cases hj : j < L
    · simp [code,data,bit,score,hj,B.same,min_eq_left hj.le,mul_ite]
    · simp [code,data,bit,score,hj,B.empty hd,min_eq_right (le_of_not_gt hj)]

variable {V : Type} [Fintype V] [DecidableEq V]

theorem polynomial (hd : 0 < d) (e : Option (Fin b) ↪ V) :
    Realized d (fun x => B.read (fun k => x (e k))) := by
  unfold read
  apply (Realized.switch _ _ hd).add
  apply Realized.sum
  intro i
  let a := Function.Embedding.some.trans e
  have h := Realized.term ((B.support i).map a)
    (by rw [card_map,B.width] : ((B.support i).map a).card ≤ d) ((-2:ℤ)^i.val)
  simp only [mon,prod_map] at h
  exact h

end Book
end Higher
