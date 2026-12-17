import Frontiers.Pauling
import Stars.Isomorphism
import Frontiers.Transfer
/-! Complete graphs and existence of Eulerian orientations. -/
noncomputable section
namespace Ice
open Stars Real Finset

abbrev Pairs (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
def complete (n : ℕ) : Host (Fin n) (Pairs n) where
  a e := e.val.1
  b e := e.val.2
  loopless e := ne_of_lt e.property
  simple e f h := by
    have a := Set.ext_iff.mp h e.val.1
    have b := Set.ext_iff.mp h e.val.2
    simp at a b
    have x := e.property
    have y := f.property
    apply Subtype.ext;apply Prod.ext <;> omega

lemma complete_degree (d : ℕ) (i : Fin (d+1)) : degree (complete (d+1)) i = d := by
  have b : (complete (d+1)).nb univ i = univ.erase i := by
    ext j;rw [Host.adjacent,mem_erase]
    constructor
    · rintro ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact ⟨((complete _).loopless e).symm,mem_univ _⟩
      exact ⟨(complete _).loopless e,mem_univ _⟩
    intro h
    rcases lt_or_gt_of_ne h.1 with a|a
    · exact ⟨⟨(j,i),a⟩,Or.inr ⟨rfl,rfl⟩⟩
    exact ⟨⟨(i,j),a⟩,Or.inl ⟨rfl,rfl⟩⟩
  rw [degree,← Four.deg,b,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.add_sub_cancel]

lemma eo_pos {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Host V E) (he : evenDegrees G) : 0 < (EO G:ℝ) := by
  obtain ⟨x,h⟩ := exists_orientation G he
  exact_mod_cast (show 0 < EO G from card_pos.mpr ⟨x,mem_filter.mpr
    ⟨mem_univ _,fun v _ => h v⟩⟩)

end Ice
