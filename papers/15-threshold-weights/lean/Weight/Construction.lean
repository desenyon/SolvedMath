module

public import Weight.Labels

@[expose] public section
noncomputable section
namespace Weight.Colors
open Finset
open scoped Classical
variable {d K B : ℕ}

def size (h : ℕ) : Name d K B → ℕ
  | .inl _ => h
  | .inr _ => 0

abbrev Vars (d K B h : ℕ) := Slot (size (d:=d) (K:=K) (B:=B) h)

theorem diff {A : Type} {s t : Finset A} (hd : Disjoint s t) (hs : 0 < s.card) : s ≠ t := by
  rintro rfl
  obtain ⟨i,hi⟩ := card_pos.mp hs
  exact disjoint_left.mp hd hi hi

def stage (hd : 0 < d) (h : ℕ) (u : Index d K B) :
    Stage (size (d:=d) (K:=K) (B:=B) h) d h where
  w := ⟨⟨stub u,stub_inj u⟩, fun _ => rfl⟩
  a := ⟨⟨main u false,main_inj u false⟩,fun _ => rfl⟩
  b := ⟨⟨main u true,main_inj u true⟩,fun _ => rfl⟩
  wa := diff (mw u u false).symm ((card_W u).symm ▸ hd)
  wb := diff (mw u u true).symm ((card_W u).symm ▸ hd)
  ab := diff (mm u (show false ≠ true by decide)) ((card_M u false).symm ▸ hd)

theorem subset_side {A : Type} [DecidableEq A] {s t u : Finset A}
    (hu : u ⊆ s ∪ t) (h : Disjoint u t) (he : s.card = u.card) : u = s := by
  refine eq_of_subset_of_card_le ?_ he.le
  intro a ha
  exact (mem_union.mp (hu ha)).resolve_right (disjoint_left.mp h ha)

variable (hd : 0 < d) (h : ℕ)

theorem owns {u : Index d K B} {s : Finset (Name d K B)} (ho : (stage hd h u).Own s) :
    s = W u ∨ ∃ b, s = M u b := by
  rcases ho with e|e|e
  · exact .inl e
  · exact .inr ⟨false,e⟩
  · exact .inr ⟨true,e⟩

theorem simple_link (u i j : Index d K B) (a : Bool) :
    Link (stage hd h) rank u (M i a) (W j) := by
  refine ⟨mw i j a,?_⟩
  intro v _ s ho hs
  rcases owns hd h ho with rfl|⟨b,rfl⟩
  · rw [union_comm] at hs
    exact Or.inr (subset_side hs (mw i v a).symm (by rw [card_W,card_W]))
  · exact Or.inl (subset_side hs (mw v j b) (by rw [card_M,card_M]))

theorem paired_link (u : Index d K B) (a b : Bool) (hab : a ≠ b) :
    Link (stage hd h) rank u (M u a) (M u b) := by
  refine ⟨mm u hab,?_⟩
  intro v hr s ho hs
  rcases owns hd h ho with rfl|⟨c,rfl⟩
  · exact Or.inl (subset_side hs (mw u v b).symm (by rw [card_M,card_W]))
  · exact no_mixing hr hab hs

theorem design : Design (stage (K:=K) (B:=B) hd h) rank := by
  constructor
  · intro i j s hi hj
    rcases owns hd h hi with rfl|⟨a,rfl⟩ <;> rcases owns hd h hj with he|⟨b,he⟩
    · by_contra hn
      exact diff (ww hn) (by rw [card_W];exact hd) he
    · exact (diff (mw j i b).symm (by rw [card_W];exact hd) he).elim
    · exact (diff (mw i j a) (by rw [card_M];exact hd) he).elim
    · exact same he
  · intro i
    have h0 := simple_link hd h i i i false
    refine ⟨h0.1.symm,?_⟩
    intro v hr s ho hs
    exact (h0.2 v hr s ho (by rw [union_comm];exact hs)).symm
  · exact fun i => paired_link hd h i false true (by decide)
  · exact fun i => paired_link hd h i true false (by decide)
  · intro i j hij s hs
    rcases owns hd h hs with rfl|⟨a,rfl⟩
    · change Link _ _ _ _ (W j)
      refine ⟨ww hij,?_⟩
      intro v _ t ho ht
      rcases owns hd h ho with rfl|⟨a,rfl⟩
      · by_cases he : v = j
        · exact .inr (by rw [he])
        · exact .inl (subset_side ht (ww he) (by rw [card_W,card_W]))
      · exact .inl (subset_side ht (mw v j a) (by rw [card_W,card_M]))
    · exact simple_link hd h i i j a

theorem card_index : Fintype.card (Index d K B) = B.choose d * Fintype.card (Code d K) := by
  rw [Fintype.card_prod,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]

theorem card_vars :
    Fintype.card (Vars d K B h) = B * 2^K * 2^h + Fintype.card (Index d K B) * d := by
  rw [Fintype.card_sigma]
  have hc (g : Name d K B) : Fintype.card (Finset (Fin (size h g))) = 2 ^ size h g := by
    rw [Fintype.card_finset,Fintype.card_fin]
  simp_rw [hc]
  rw [Fintype.sum_sum_type]
  simp [size]

include hd in
theorem construction (hn : 0 < Fintype.card (Index d K B)) :
    Amplifies (Poly (Vars d K B h) d) (Fintype.card (Idx (Vars d K B h) d))
      (Real.exp ((Fintype.card (Index d K B):ℝ) * rate d h)) := by
  have := Fintype.card_pos_iff.mp hn
  exact design_amplifies (design (K:=K) (B:=B) hd h)

end Weight.Colors
