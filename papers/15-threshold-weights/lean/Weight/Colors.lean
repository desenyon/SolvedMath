module

public import Weight.Rate

@[expose] public section
noncomputable section
namespace Weight
open Finset
namespace Colors
variable {d K : ℕ}

abbrev Row (d : ℕ) := Fin d → Bool
abbrev Grid (d K : ℕ) := Fin K → Row d

def uniform (v : Row d) : Prop := ∃ b, ∀ i, v i = b

instance (v : Row d) : Decidable (uniform v) := by unfold uniform; infer_instance

abbrev Code (d K : ℕ) := {z : Fin K × Grid d K //
  (∀ j, j < z.1 → ¬ uniform (z.2 j)) ∧ z.2 z.1 = (fun _ => false)}

def col (c : Code d K) : Fin K := c.val.1
def ink (c : Code d K) (b : Bool) (i : Fin d) (j : Fin K) :=
  if j = col c then b else c.val.2 j i

@[simp] theorem ink_col (c : Code d K) (b : Bool) (i : Fin d) :
    ink c b i (col c) = b := by simp [ink]

theorem first {c : Code d K} {j : Fin K} {b : Bool} (h : j ≤ col c)
    (he : ∀ i, ∃ a, ink c a i j = b) : j = col c := by
  by_contra hn
  apply c.property.1 j (lt_of_le_of_ne h hn)
  refine ⟨b,fun i => ?_⟩
  obtain ⟨a,ha⟩ := he i
  simpa [ink,hn] using ha

theorem recover {c c' : Code d K} {a b : Bool} (h : ∀ i, ink c a i = ink c' b i) :
    c = c' := by
  have he : col c = col c' := by
    rcases le_total (col c) (col c') with hl|hl
    · exact first (b:=a) hl fun i => ⟨b,by rw [← h i,ink_col]⟩
    · symm
      apply first (b:=b) hl
      exact fun i => ⟨a,by rw [h i,ink_col]⟩
  apply Subtype.ext
  refine Prod.ext he ?_
  funext j i
  by_cases hj : j = col c
  · subst j
    change c.val.2 c.val.1 i = c'.val.2 (col c) i
    rw [c.property.2,he]
    exact congrFun c'.property.2.symm i
  · simpa [ink,← he,hj] using congrFun (h i) j

theorem encode (x : Grid d K) (hx : ∃ j, uniform (x j)) :
    ∃ c : Code d K, ∃ b, ∀ i j, ink c b i j = x j i := by
  let s := univ.filter fun j => uniform (x j)
  have hn : s.Nonempty := by
    obtain ⟨j,hj⟩ := hx
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let j := s.min' hn
  obtain ⟨b,hb⟩ := (mem_filter.mp (s.min'_mem hn)).2
  let y := Function.update x j (fun _ => false)
  have hy : ∀ k, k < j → ¬uniform (y k) := by
    intro k hk hu
    rw [show y k = x k from Function.update_of_ne hk.ne _ _] at hu
    exact hk.not_ge (min'_le s k (mem_filter.mpr ⟨mem_univ _,hu⟩))
  let c : Code d K := ⟨(j,y),hy,Function.update_self ..⟩
  refine ⟨c,b,fun i k => ?_⟩
  by_cases he : k = j
  · subst k; exact (ink_col c b i).trans (hb i).symm
  · simp [ink,col,c,y,he]

theorem count :
    ((2^d:ℕ)^K) ≤ Fintype.card (Code d K) * 2 + (2^d - 1)^K := by
  classical
  let R := {v : Row d // ¬ uniform v}
  have hR : Fintype.card R ≤ 2^d - 1 := by
    have hl : Fintype.card R < Fintype.card (Row d) :=
      Fintype.card_lt_of_injective_not_surjective (fun v : R => v.val)
        Subtype.val_injective (by
          intro hh
          obtain ⟨v,hv⟩ := hh (fun _ => false)
          exact v.property ⟨false,fun i => congrFun hv i⟩)
    simp only [Row,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at hl
    omega
  let f : (Code d K × Bool) ⊕ (Fin K → R) → Grid d K
    | .inl (c,b) => fun j i => ink c b i j
    | .inr y => fun j => (y j).val
  have hs : Function.Surjective f := by
    intro x
    by_cases hx : ∃ j, uniform (x j)
    · obtain ⟨c,b,h⟩ := encode x hx
      exact ⟨.inl (c,b),funext fun j => funext fun i => h i j⟩
    · push Not at hx
      exact ⟨.inr (fun j => ⟨x j,hx j⟩),rfl⟩
  have hl := Fintype.card_le_of_surjective f hs
  simp only [Grid,Row,Fintype.card_sum,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin] at hl
  exact hl.trans (Nat.add_le_add_left (Nat.pow_le_pow_left hR K) _)

end Colors
end Weight
