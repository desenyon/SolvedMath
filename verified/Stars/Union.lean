import Stars.Packing

/-! Disjoint unions and their counting law. -/
namespace Stars.Host
open Finset
variable {V E U D : Type} (G : Host V E) (H : Host U D)

def join : Host (V ⊕ U) (E ⊕ D) where
  a := Sum.map G.a H.a
  b := Sum.map G.b H.b
  loopless e := by cases e <;> simp [G.loopless,H.loopless]
  simple e f h := by
    have a := fun i : V => Set.ext_iff.mp h (Sum.inl i)
    have b := fun j : U => Set.ext_iff.mp h (Sum.inr j)
    cases e with
    | inl e =>
      cases f with
      | inl f =>
        exact congrArg Sum.inl (G.simple e f (by ext i;simpa using a i))
      | inr f => simpa using a (G.a e)
    | inr e =>
      cases f with
      | inl f => simpa using b (H.a e)
      | inr f =>
        exact congrArg Sum.inr (H.simple e f (by ext i;simpa using b i))

variable [Fintype V] [Fintype E] [Fintype U] [Fintype D]
    [DecidableEq V] [DecidableEq E] [DecidableEq U] [DecidableEq D]
omit [DecidableEq E] [DecidableEq D] in
lemma valid_join (x : E ⊕ D → Bool) :
    (G.join H).valid univ x ↔ G.valid univ (x ∘ Sum.inl) ∧ H.valid univ (x ∘ Sum.inr) := by
  have l (i : V) (c : Bool) : (((G.join H).inc univ (.inl i)).filter fun e => x e = c).card =
      ((G.inc univ i).filter fun e => x (.inl e) = c).card := by
    symm
    refine card_bij (fun e _ => Sum.inl e) (fun e h => ?_) (by simp) ?_
    · simpa [inc,join] using h
    · rintro (e|e) h
      · exact ⟨e,by simpa [inc,join] using h,rfl⟩
      · simp [inc,join] at h
  have r (j : U) (c : Bool) : (((G.join H).inc univ (.inr j)).filter fun e => x e = c).card =
      ((H.inc univ j).filter fun e => x (.inr e) = c).card := by
    symm
    refine card_bij (fun e _ => Sum.inr e) (fun e h => ?_) (by simp) ?_
    · simpa [inc,join] using h
    · rintro (e|e) h
      · simp [inc,join] at h
      · exact ⟨e,by simpa [inc,join] using h,rfl⟩
  simp only [valid,mem_univ,forall_true_left,Sum.forall,good,l,r,Function.comp_apply]

theorem count_join : (G.join H).count = G.count * H.count := by
  unfold count
  rw [← card_product]
  let e := Equiv.sumArrowEquivProdArrow E D Bool
  have m (x) : x ∈ univ.filter ((G.join H).valid univ) ↔
      e x ∈ (univ.filter (G.valid univ)) ×ˢ (univ.filter (H.valid univ)) := by
    simp [valid_join];rfl
  refine card_bij (fun x _ => e x) (fun x hx => (m x).mp hx) (fun _ _ _ _ h => e.injective h) ?_
  intro y hy
  exact ⟨e.symm y,(m _).mpr (by simpa using hy : e (e.symm y) ∈ _),e.apply_symm_apply y⟩

omit [Fintype V] [Fintype U] [DecidableEq E] [DecidableEq D] in
lemma nb_join (u v : V ⊕ U) : v ∈ (G.join H).nb univ u ↔
    match u,v with
    | .inl i,.inl j => j ∈ G.nb univ i
    | .inr i,.inr j => j ∈ H.nb univ i
    | _,_ => False := by
  cases u <;> cases v <;> simp [nb,join,inc,other,Sum.exists,ite_eq_iff]

end Stars.Host
