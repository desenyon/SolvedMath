import Stars.Spin

/-! A quantitative three-factor Hölder estimate for a single coordinate. -/
noncomputable section
namespace Stars
open Finset
variable {V : Type} [DecidableEq V]
def PairType (a b : ℝ) :=
  (a = 8/9 ∧ b = 8/9) ∨ (a = 4/3 ∧ b = 8/9) ∨ (a = 8/9 ∧ b = 4/3)

lemma local_range (s : Finset V) (h : s.card ≤ 3) (x : V → Bool) :
    8/9 ≤ localF s x ∧ localF s x ≤ 4/3 := by
  rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 by omega) with e|e|e|e
  · simp [card_eq_zero.mp e,localF];norm_num
  · obtain ⟨a,rfl⟩ := card_eq_one.mp e
    cases h1 : x a <;> norm_num [localF,av_bool,wt,sgn,h1]
  · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp e
    cases h1 : x a <;> cases h2 : x b <;> norm_num [localF,av_bool,wt,sgn,h1,h2,ab]
  · obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp e
    cases h1 : x a <;> cases h2 : x b <;> cases h3 : x c <;>
      norm_num [localF,av_bool,wt,sgn,h1,h2,h3,ab,ac,bc]

lemma other_two (s : Finset V) (i : V) (hi : i ∈ s) (h : s.card = 3) :
    ∃ t u, t ≠ i ∧ u ≠ i ∧ t ≠ u ∧ s = {i,t,u} := by
  obtain ⟨t,u,l,eq⟩ := card_eq_two.mp (show (s.erase i).card = 2 by rw [card_erase_of_mem hi,h])
  have a : t ∈ s.erase i := by simp [eq]
  have b : u ∈ s.erase i := by simp [eq]
  exact ⟨t,u,(mem_erase.mp a).1,(mem_erase.mp b).1,l,by rw [← eq,insert_erase hi]⟩

lemma factor_tuple (s : Finset V) (i : V) (hi : i ∈ s) (h : s.card = 3) (x : V → Bool) :
    PairType (localF s x) (localF s (flip i x)) := by
  obtain ⟨t,u,a,b,c,rfl⟩ := other_two s i hi h
  cases h1 : x i <;> cases h2 : x t <;> cases h3 : x u <;>
    norm_num [PairType,localF,av_bool,wt,sgn,flip,shift,h1,h2,h3,a,b,c,a.symm,b.symm]

def flatAt (s : Finset V) (i : V) (x : V → Bool) := localF s x = localF s (flip i x)

lemma flat_iff (i t u : V) (a : t ≠ i) (b : u ≠ i) (c : t ≠ u) (x : V → Bool) :
    flatAt {i,t,u} i x ↔ x t ≠ x u := by
  cases h1 : x i <;> cases h2 : x t <;> cases h3 : x u <;>
    norm_num [flatAt,localF,av_bool,wt,sgn,flip,shift,h1,h2,h3,a,b,c,a.symm,b.symm]

lemma toggles (s : Finset V) (i t : V) (hi : i ∈ s) (ht : t ∈ s) (ne : t ≠ i)
    (h : s.card = 3) (x : V → Bool) :
    flatAt s i (flip t x) ↔ ¬flatAt s i x := by
  obtain ⟨t',u,a,b,c,rfl⟩ := other_two s i hi h
  simp only [mem_insert,mem_singleton,ne,false_or] at ht
  rw [flat_iff _ _ _ a b c,flat_iff _ _ _ a b c]
  rcases ht with p|p <;> subst t <;> cases h1 : x t' <;> cases h2 : x u <;> simp [flip,shift,h1,h2,c,c.symm]

lemma strict_three (a b c d e f : ℝ) (h : PairType a b) (k : PairType c d)
    (l : PairType e f) (mix : ¬(a = b ↔ c = d)) :
    (a*c*e+b*d*f)^3 ≤ (193/200:ℝ)^3 * ((a^3+b^3)*(c^3+d^3)*(e^3+f^3)) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at mix ⊢
end Stars
