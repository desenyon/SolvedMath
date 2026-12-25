module
public import Higher.Pins

@[expose] public section
noncomputable section
namespace Higher
open Finset

abbrev Slots (D : ℕ) := Fin (3*D)

def Hard (n d D r : ℕ) : Prop :=
  ∃ (p : (Fin n → Bool) → ℤ) (s : Finset (Fin n)), s.card = d ∧ Realized d p ∧
    ∀ c : Coeff (Fin n), Bounded D c → (∀ x, p x = 0 ↔ val c x = 0) →
      c s ≠ 0 ∧ 2^r ∣ (c s).natAbs ∧ 2^r ≤ (c s).natAbs

variable {n d D b L : ℕ}

theorem Hard.weaken {r t : ℕ} (h : Hard n d D r) (ht : t ≤ r) : Hard n d D t := by
  obtain ⟨p,s,hs,hp,hc⟩ := h
  refine ⟨p,s,hs,hp,fun c h1 h2 => ?_⟩
  obtain ⟨hne,hd,_⟩ := hc c h1 h2
  have hh := dvd_trans (pow_dvd_pow 2 ht) hd
  exact ⟨hne,hh,Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne)) hh⟩

namespace Book
variable (B : Book b d L) (e : Slots D × Option (Fin b) ↪ Fin n)

def source (x : Fin n → Bool) := ∑ j : Slots D, B.read (fun k => x (e (j,k)))

theorem source_poly (hd : 0 < d) : Realized d (B.source e) := by
  apply Realized.sum
  intro j
  exact B.polynomial hd ⟨fun k => e (j,k), fun _ _ h => congrArg Prod.snd (e.injective h)⟩

include B e in
theorem hard (hd : 0 < d) (hD : 0 < D) (s : Finset (Fin n)) (hs : s.card = d)
    (hdis : ∀ a, e a ∉ s) : Hard n d D (L - 3*D) := by
  let u := Function.extend e Prod.fst (fun _ => (⟨0, by omega⟩ : Slots D))
  let g := Function.extend e (fun w a => B.code a w.2) (fun i _ => point s i)
  have hg (i) (hi : i ∈ s) (a) : g i a = true := by
    have hn : ¬ ∃ v, e v = i := by
      rintro ⟨v,rfl⟩
      exact hdis v hi
    simp [g,Function.extend_apply' _ _ _ hn,point,hi]
  have he : (fun i => g i (some L)) = point s := by
    ext i
    by_cases h : ∃ a, e a = i
    · obtain ⟨a,rfl⟩ := h
      simp [g,e.injective.extend_apply,B.last,point,hdis]
    · simp only [g,Function.extend_apply' _ _ _ h]
  have eq (y : Slots D → Letter) :
      pin s (B.source e) (fun i => g i (y (u i))) = stat y (score L) := by
    rw [pin_full _ _ _ (fun i hi => hg i hi _)]
    unfold source stat
    apply sum_congr rfl
    intro j _
    simp only [g,u,e.injective.extend_apply,B.decode hd]
  refine ⟨_,s,hs,(B.source_poly e hd).pin hs,?_⟩
  intro c hc hr
  have hv (t) (ht : t ⊂ s) : val c (point t) = 0 := by
    apply (hr _).mp
    have h0 (a) : point t (e a) = false := by
      simp [point,show e a ∉ t from fun h => hdis a (ht.1 h)]
    have hh : B.source e (point t) = B.source e (fun _ => false) := by simp only [source,h0]
    rw [pin,hh,mono_point,mono_point]
    simp [ht.2]
  have hterm : val c (fun i => g i (some L)) = c s := by rw [he,isolate c s hv]
  obtain ⟨hne,hdiv⟩ := obstruction hD u g hc hterm (fun y => by rw [← eq,hr])
  exact ⟨hne,hdiv,Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne)) hdiv⟩

end Book

theorem construction (hd : 0 < d) (hD : 0 < D) (hn : 3*D*(b+1)+d ≤ n) :
    Hard n d D (b.choose d - 3*D) := by
  obtain ⟨B⟩ := book b d
  obtain ⟨e⟩ : Nonempty ((Slots D × Option (Fin b) ⊕ Fin d) ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Slots])
  let s := univ.map (Function.Embedding.inr.trans e)
  apply B.hard (Function.Embedding.inl.trans e) hd hD s (by simp [s])
  intro a h
  obtain ⟨j,_,hj⟩ := mem_map.mp h
  have he : (Sum.inr j : Slots D × Option (Fin b) ⊕ Fin d) = Sum.inl a := e.injective hj
  contradiction

end Higher
