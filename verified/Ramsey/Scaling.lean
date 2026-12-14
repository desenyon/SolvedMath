import Ramsey.Scarcity

namespace DoubleStar
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : Coloring V (Fin 3)} {a : ℕ}

def enlarge (G : Coloring V (Fin 3)) (d : V → Fin 3) (r : ℕ) :
    Coloring (V × Fin r) (Fin 3) where
  col x y := if x.1 = y.1 then d x.1 else G.col x.1 y.1
  symm x y := by
    by_cases h : x.1 = y.1
    · simp [h]
    · simp [h, Ne.symm h,G.symm x.1 y.1]

theorem enlarge_fails (h : Fails G a) (r A : ℕ) (hr : 1 ≤ r)
    (size : (a+1)*r ≤ A+1) :
    ∃ d, Fails (enlarge G d r) A := by
  choose d hd using safe h
  let H := enlarge G d r
  let box (S : Finset V) := S ×ˢ (univ : Finset (Fin r))
  have cap (x : V × Fin r) (c : Fin 3) :
      D H x c ⊆ box (insert x.1 (D G x.1 c)) := by
    intro z hz
    obtain ⟨ne,k⟩ := (memD H).mp hz
    by_cases e : x.1 = z.1
    · simp [box,e]
    · have u : z.1 ∈ D G x.1 c := (memD G).mpr ⟨Ne.symm e,by simpa [H,enlarge,e] using k⟩
      exact mem_product.mpr ⟨mem_insert_of_mem u,mem_univ _⟩
  have bound (x : V × Fin r) (c) (p : (D G x.1 c).card ≤ a) : (D H x c).card ≤ A := by
    have e : insert x (D H x c) ⊆ box (insert x.1 (D G x.1 c)) :=
      insert_subset (by simp [box]) (cap x c)
    have f := card_le_card e
    unfold box at f
    rw [card_insert_of_not_mem (by simp), card_product, card_univ, Fintype.card_fin,
      card_insert_of_not_mem (by simp)] at f
    exact Nat.le_of_succ_le_succ (f.trans ((Nat.mul_le_mul_right _ (Nat.succ_le_succ p)).trans size))
  have both (x y : V × Fin r) (c) (S : Finset V) (p : S.card ≤ 2*a+1)
      (l : insert x.1 (D G x.1 c) ⊆ S) (k : insert y.1 (D G y.1 c) ⊆ S) :
      (D H x c ∪ D H y c).card ≤ 2*A+1 := by
    have z : D H x c ∪ D H y c ⊆ box S :=
      union_subset ((cap x c).trans (product_subset_product l (Subset.refl _)))
        ((cap y c).trans (product_subset_product k (Subset.refl _)))
    have b := card_le_card z
    unfold box at b; rw [card_product, card_univ,Fintype.card_fin] at b
    have w := b.trans (Nat.mul_le_mul_right r p)
    nlinarith
  refine ⟨d,?_⟩
  change Fails H A
  intro x y c _ hc
  by_cases eq : x.1 = y.1
  · have t : d x.1 ≠ c := by simpa only [H,enlarge,if_pos eq] using hc
    right;right
    apply both x y c (insert x.1 (D G x.1 c))
    · exact (card_insert_le ..).trans (Nat.succ_le_succ (hd _ _ t))
    · exact Subset.refl _
    · rw [eq]
  have k : G.col x.1 y.1 ≠ c := by simpa [H,enlarge,eq] using hc
  rcases h x.1 y.1 c eq k with u|u|u
  · exact Or.inl (bound x c u)
  · exact Or.inr (Or.inl (bound y c u))
  right;right
  apply both x y c _ u
  · exact insert_subset (mem_union_right _ ((memD G).mpr ⟨eq,by rw [G.symm];exact k⟩)) subset_union_left
  · exact insert_subset (mem_union_left _ ((memD G).mpr ⟨Ne.symm eq,k⟩)) subset_union_right

theorem scaling {a n : ℕ} (h : Bad 3 a a n) (r A : ℕ) (hr : 1 ≤ r) (size : (a+1)*r ≤ A+1) :
    Bad 3 A A (n*r) := by
  classical
  obtain ⟨U,w,C,rfl,h⟩ := h
  obtain ⟨d,hd⟩ := enlarge_fails ((criterion C a).mp h) r A hr size
  exact ⟨_,inferInstance,enlarge C d r,by simp,(criterion _ _).mpr hd⟩
end DoubleStar
