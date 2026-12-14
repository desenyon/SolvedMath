import Stars.Bound
import Stars.Block

/-! Sharpness. A literal graph with k copies of K₃,₃ and r isolated vertices. -/
namespace Stars
open Finset
abbrev BV := B3 ⊕ B3
abbrev BE := B3 × B3

def copies (k r : ℕ) : Host ((Fin k × BV) ⊕ Fin r) (Fin k × BE) where
  a e := .inl (e.1, block.a e.2)
  b e := .inl (e.1, block.b e.2)
  loopless e := by simp [block.loopless e.2]
  simple e f h := by
    have a := Set.ext_iff.mp h (Sum.inl (e.1,block.a e.2))
    have b := Set.ext_iff.mp h (Sum.inl (e.1,block.b e.2))
    simp [block] at a b
    exact Prod.ext a.1 (Prod.ext a.2 b.2)

lemma restrict_count (k r : ℕ) (x : Fin k × BE → Bool) (i : Fin k) (v : BV) (b : Bool) :
    (((copies k r).inc univ (.inl (i,v))).filter fun e => x e = b).card =
    ((block.inc univ v).filter fun e => x (i,e) = b).card := by
  symm
  refine card_bij (fun e _ => (i,e)) ?_ ?_ ?_
  · intro e h; simpa [Host.inc,copies] using h
  · intro a _ c _ eq; exact (Prod.mk.inj eq).2
  · rintro ⟨j,e⟩ h
    simp [Host.inc,copies] at h
    have ij : i = j := by rcases h.1 with h|h <;> exact h.1
    subst j; exact ⟨e,by simpa [Host.inc] using h,rfl⟩

lemma copies_valid (k r : ℕ) (x : Fin k × BE → Bool) :
    (copies k r).valid univ x ↔ ∀ i ∈ univ, block.valid univ (fun e => x (i,e)) := by
  constructor
  · intro h i _ v _
    have t := h (.inl (i,v)) (mem_univ _)
    unfold Host.good at *
    simpa only [restrict_count] using t
  · intro h v _
    cases v with
    | inr j => simp [Host.good, Host.inc,copies]
    | inl p =>
      obtain ⟨i,v⟩ := p
      unfold Host.good
      rw [restrict_count,restrict_count]
      exact h i (mem_univ _) v (mem_univ _)

theorem copies_count (k r : ℕ) : (copies k r).count = 102^k := by
  let w (x : BE → Bool) := if block.valid univ x then (1:ℕ) else 0
  have hw : (∑ x, w x) = 102 := by
    simpa [w,sum_boole,Host.count] using block_count
  have e := Fintype.prod_sum (ι:=Fin k) (κ:=fun _ => BE → Bool) (fun _ x => w x)
  have h : (∑ y : Fin k → BE → Bool, ∏ i, w (y i)) = 102^k := by
    rw [← e];simp [hw]
  rw [← h,Host.count]
  have h' (G : Host ((Fin k × BV) ⊕ Fin r) (Fin k × BE)) :
      (univ.filter (G.valid univ)).card = ∑ x, if G.valid univ x then (1:ℕ) else 0 := by simp [sum_boole]
  rw [h']
  apply Fintype.sum_equiv (Equiv.curry _ _ _)
  intro x
  simp only [w,prod_boole,Equiv.curry_apply,Function.curry]
  split
  · rename_i hh; exact (if_pos ((copies_valid k r x).mp hh)).symm
  · rename_i hh; exact (if_neg (mt (copies_valid k r x).mpr hh)).symm
end Stars
