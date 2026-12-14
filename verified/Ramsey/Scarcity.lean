import Ramsey.Criterion
namespace DoubleStar
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : Coloring V (Fin 3)} {a : ℕ}

lemma third (c d : Fin 3) : ∃ e : Fin 3, e ≠ c ∧ e ≠ d := by
  revert c d; decide

lemma spread (G : Coloring V (Fin 3)) (x : V) (c d : Fin 3) (ne : c ≠ d) :
    Fintype.card V ≤ (D G x c).card + (D G x d).card + 1 := by
  have sub : univ ⊆ insert x (D G x c ∪ D G x d) := by
    intro z _
    simp only [mem_insert,mem_union,memD]
    by_cases ez : z = x
    · exact Or.inl ez
    by_cases e : G.col x z = c
    · exact Or.inr (Or.inr ⟨ez,e ▸ ne⟩)
    exact Or.inr (Or.inl ⟨ez,e⟩)
  simpa only [card_univ] using (card_le_card sub).trans
    ((card_insert_le ..).trans (Nat.add_le_add_right (card_union_le ..) 1))

lemma light (h : Fails G a) (x : V) (c : Fin 3) (hx : 2*a < (D G x c).card)
    (z : V) (hz : z ∈ D G x c) : (D G z c).card ≤ a := by
  obtain ⟨ne,k⟩ := (memD G).mp hz
  have m : x ∈ D G z c := (memD G).mpr ⟨ne.symm,by rw [G.symm]; exact k⟩
  have l : insert x (D G x c) ⊆ D G x c ∪ D G z c :=
    insert_subset (mem_union_right _ m) subset_union_left
  have e := card_le_card l
  rw [card_insert_of_not_mem (by simp)] at e
  have p := h x z c ne.symm k
  omega

lemma unique_big (h : Fails G a) (x : V) (c d : Fin 3)
    (hc : 2*a < (D G x c).card) (hd : 2*a < (D G x d).card) : c = d := by
  have low : 2*a+1 < Fintype.card V := by
    have p := card_le_univ (insert x (D G x c))
    rw [card_insert_of_not_mem (by simp)] at p
    omega
  have single (k) (hk : c ≠ k) (big : 2*a < (D G x k).card) (z) (hz : z ∈ D G x c) :
      G.col x z = k := by
    by_contra e
    have i := light h x c hc z hz
    have j := light h x k big z ((memD G).mpr ⟨((memD G).mp hz).1,e⟩)
    have := spread G z c k hk; omega
  by_contra ne
  obtain ⟨e,ec,ed⟩ := third c d
  have sub : D G x c ⊆ D G x e := by
    intro z hz; exact (memD G).mpr ⟨((memD G).mp hz).1, by rw [single d ne hd z hz]; exact ed.symm⟩
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (D G x c).card by omega)
  exact ed ((single e ec.symm (hc.trans_le (card_le_card sub)) z hz).symm.trans (single d ne hd z hz))

lemma safe (h : Fails G a) (x : V) :
    ∃ d, ∀ c, d ≠ c → (D G x c).card ≤ 2*a := by
  by_cases e : ∃ d, 2*a < (D G x d).card
  · obtain ⟨d,hd⟩ := e
    exact ⟨d,fun c hc => Nat.le_of_not_lt fun b => hc (unique_big h x d c hd b)⟩
  push_neg at e; exact ⟨0,fun c _ => e c⟩

theorem order_bound (h : Fails G a) : Fintype.card V ≤ 3*a+2 := by
  by_contra! big
  have no (x : V) (c : Fin 3) : (D G x c).card ≤ 2*a := by
    by_contra! hx
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (D G x c).card by omega)
    have i := light h x c hx z hz
    obtain ⟨d,hd⟩ := safe h z
    obtain ⟨k,kc,kd⟩ := third c d
    have := spread G z c k kc.symm
    have r := hd k kd.symm
    omega
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have eq (z : V) :
      (if z ≠ x ∧ G.col x z ≠ 0 then (1:ℕ) else 0) +
      (if z ≠ x ∧ G.col x z ≠ 1 then (1:ℕ) else 0) +
      (if z ≠ x ∧ G.col x z ≠ 2 then (1:ℕ) else 0) =
      if z ≠ x then 2 else 0 := by
    by_cases ne : z = x
    · simp [ne]
    simp only [ne_eq,ne,not_false_eq_true,true_and,if_true]
    generalize G.col x z = t; revert t; decide
  have q := sum_congr (s₁:=univ) rfl (fun z _ => eq z)
  rw [sum_add_distrib,sum_add_distrib, sum_boole,sum_boole,sum_boole,← sum_filter] at q
  rw [show univ.filter (fun z => z ≠ x) = univ.erase x by ext; simp,
    sum_const,card_erase_of_mem (mem_univ _),card_univ,smul_eq_mul] at q
  have p := no x 0; have r := no x 1; have s := no x 2
  unfold D at p r s
  simp only [Nat.cast_id] at q
  omega
end DoubleStar
