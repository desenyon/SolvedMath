module
public import AF.Contract

@[expose] public section
noncomputable section
namespace AF
open Finset Function Sum
variable {J : Type} [DecidableEq J] {f g : Joint J}

def aligns (S : Finset J) (L : List J) (z : J ⊕ J → ℂ) :=
  (∀ i ∉ L, i ∉ S → z (inl i) = 0) ∨ (∃ i ∉ L, i ∉ S ∧ z (inr i) = 0)

theorem aligned_tail {i : J} {L : List J} {S : Finset J} {z : J ⊕ J → ℂ}
    (hi : i ∉ L) (hz : aligns S (i::L) z)
    {x y : ℂ} (he : x = 0 ∨ y = 0) :
    aligns S L (update (update z (inl i) x) (inr i) y) := by
  rcases hz with h|⟨j,hj,hs,hz⟩
  · by_cases ha : i ∉ S ∧ y=0
    · exact Or.inr ⟨i,hi,ha.1,by simp [ha.2]⟩
    left
    intro j hj hs
    by_cases e : j=i
    · subst j
      have : x=0 := he.resolve_right (fun h => ha ⟨hs,h⟩)
      simp [this]
    simpa [e] using h j (by simp [hj,e]) hs
  simp only [List.mem_cons,not_or] at hj
  exact Or.inr ⟨j,hj.2,hs,by simp [hj.1,hz]⟩

theorem contract_eq (S : Finset J)
    (h : ∀ z, aligns S [] z → f z = g z)
    {L : List J} (hn : L.Nodup) (z) (hz : aligns S L z) :
    contract L f z = contract L g z := by
  induction L generalizing z with
  | nil => exact h z hz
  | cons i L ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    have hh {x y : ℂ} (he : x=0 ∨ y=0) :
        pin (inl i) (inr i) x y (contract L f) z =
        pin (inl i) (inr i) x y (contract L g) z :=
      ih hn _ (aligned_tail hi hz he)
    unfold contract elim dx dy
    rw [hh (x:=1) (Or.inr rfl),hh (x:=0) (y:=0) (Or.inl rfl),hh (y:=1) (Or.inl rfl)]

def simple (S T : Finset J) (a : ℂ) (z : J ⊕ J → ℂ) :=
  a * ∏ i ∈ T, if i ∈ S then z (inl i) else z (inr i)

theorem strip (S T : Finset J) (a : ℂ) {i : J} (hi : i ∈ T) :
    elim (inl i) (inr i) (simple S T a) = simple S (T.erase i) a := by
  funext z
  have hh (x y : ℂ) : pin (inl i) (inr i) x y (simple S T a) z =
      (if i ∈ S then x else y) * simple S (T.erase i) a z := by
    unfold pin simple
    rw [← mul_prod_erase T _ hi]
    simp only [update_self,update_of_ne (show (inl i:J ⊕ J) ≠ inr i by simp)]
    rw [mul_left_comm]
    congr 1
    congr 1
    apply prod_congr rfl
    intro j hj
    simp [(mem_erase.mp hj).1]
  unfold elim dx dy
  rw [hh,hh,hh]
  split <;> ring

theorem contraction_simple [Fintype J] (S : Finset J) (a : ℂ)
    {L : List J} (hn : L.Nodup) :
    contract L (simple S univ a) = simple S (univ \ L.toFinset) a := by
  induction L with
  | nil => simp [contract]
  | cons i L ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    rw [contract,ih hn,strip _ _ _ (by simp [hi])]
    congr 2
    ext j
    simp

theorem contraction_eval [Fintype J] (S : Finset J) (a : ℂ)
    (h : ∀ z, (∀ i ∉ S, z (inl i) = 0) → f z = a * ∏ i ∈ S, z (inl i))
    (z) :
    contract univ.toList (fun w => f w * ∏ i ∈ Sᶜ, w (inr i)) z = a := by
  have hh : ∀ w, aligns S [] w →
      f w * ∏ i ∈ Sᶜ, w (inr i) = simple S univ a w := by
    intro w hw
    unfold simple
    rw [prod_ite,show univ.filter (fun i => i ∈ S) = S by simp,
      show univ.filter (fun i => i ∉ S) = Sᶜ by ext; simp]
    rcases hw with hw|⟨i,_,hi,he⟩
    · rw [h w (fun i hi => hw i (by simp) hi),mul_assoc]
    rw [prod_eq_zero (mem_compl.mpr hi) he,mul_zero,mul_zero,mul_zero]
  rw [contract_eq S hh (nodup_toList univ) z (Or.inl (by simp)),contraction_simple S a (nodup_toList _)]
  simp [simple]

theorem contraction_sum {R : Type} [Fintype R] (F : R → Joint J) (L : List J) (z) :
    contract L (fun w => ∑ r, F r w) z = ∑ r, contract L (F r) z := by
  induction L generalizing z with
  | nil => rfl
  | cons i L ih =>
    simp only [contract,elim,dx,dy,pin,ih,sum_add_distrib,sum_sub_distrib]
