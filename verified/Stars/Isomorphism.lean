import Stars.Union
noncomputable section
namespace Stars.Host
open Finset
variable {V E U D : Type} (G : Host V E) (H : Host U D)

def links (e : E) (i j : V) :=
  G.a e = i ∧ G.b e = j ∨ G.a e = j ∧ G.b e = i

lemma links_unique {e f : E} {i j : V} (p : G.links e i j) (q : G.links f i j) : e = f := by
  apply G.simple
  rcases p with ⟨a,b⟩|⟨a,b⟩ <;> rcases q with ⟨c,d⟩|⟨c,d⟩ <;> simp [a,b,c,d,Set.pair_comm]

variable [Fintype E] [DecidableEq V]
lemma adjacent (i j : V) : j ∈ G.nb univ i ↔ ∃ e, G.links e i j := by
  constructor
  · intro h
    obtain ⟨e,he,hj⟩ := mem_image.mp h
    rcases (mem_filter.mp he).2 with rfl|rfl
    · exact ⟨e,Or.inl ⟨rfl,by simpa [other] using hj⟩⟩
    · exact ⟨e,Or.inr ⟨by simpa [other,(G.loopless e).symm] using hj,rfl⟩⟩
  · rintro ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact mem_image.mpr ⟨e,by simp [inc],by simp [other]⟩
    · exact mem_image.mpr ⟨e,by simp [inc],by simp [other,(G.loopless e).symm]⟩

variable [Fintype D] [DecidableEq U] (v : V ≃ U)
lemma edge_equiv (h : ∀ i j, j ∈ G.nb univ i ↔ v j ∈ H.nb univ (v i)) :
    ∃ f : E ≃ D, ∀ e, H.links (f e) (v (G.a e)) (v (G.b e)) := by
  have lift (e : E) : ∃ e', H.links e' (v (G.a e)) (v (G.b e)) := by
    rw [← H.adjacent,← h,G.adjacent];exact ⟨e,Or.inl ⟨rfl,rfl⟩⟩
  choose f hf using lift
  have inj : Function.Injective f := by
    intro a b k
    have r := hf a
    rw [k] at r
    rcases r with ⟨l,m⟩|⟨l,m⟩ <;> rcases hf b with ⟨u,w⟩|⟨u,w⟩
    · exact G.links_unique (Or.inl ⟨v.injective (l.symm.trans u),v.injective (m.symm.trans w)⟩)
        (Or.inl ⟨rfl,rfl⟩)
    · exact G.links_unique (Or.inr ⟨v.injective (l.symm.trans u),v.injective (m.symm.trans w)⟩)
        (Or.inl ⟨rfl,rfl⟩)
    · exact G.links_unique (Or.inr ⟨v.injective (m.symm.trans w),v.injective (l.symm.trans u)⟩)
        (Or.inl ⟨rfl,rfl⟩)
    · exact G.links_unique (Or.inl ⟨v.injective (m.symm.trans w),v.injective (l.symm.trans u)⟩)
        (Or.inl ⟨rfl,rfl⟩)
  have onto : Function.Surjective f := by
    intro b
    have q : v.symm (H.b b) ∈ G.nb univ (v.symm (H.a b)) := by
      rw [h,v.apply_symm_apply,v.apply_symm_apply,H.adjacent]
      exact ⟨b,Or.inl ⟨rfl,rfl⟩⟩
    obtain ⟨a,k⟩ := (G.adjacent ..).mp q
    have p := hf a
    refine ⟨a,?_⟩
    rcases k with ⟨l,m⟩|⟨l,m⟩ <;> rw [l,m,v.apply_symm_apply,v.apply_symm_apply] at p
    · exact H.links_unique p (Or.inl ⟨rfl,rfl⟩)
    · exact H.links_unique p (Or.inr ⟨rfl,rfl⟩)
  exact ⟨Equiv.ofBijective f ⟨inj,onto⟩,hf⟩

variable [Fintype V] [Fintype U] [DecidableEq E] [DecidableEq D]
theorem count_iso (h : ∀ i j, j ∈ G.nb univ i ↔ v j ∈ H.nb univ (v i)) :
    G.count = H.count := by
  obtain ⟨f,hf⟩ := G.edge_equiv H v h
  let e := Equiv.arrowCongr f (Equiv.refl Bool)
  have eq (x : E → Bool) (i : V) (c : Bool) :
      ((G.inc univ i).filter fun a => x a = c).card =
      ((H.inc univ (v i)).filter fun b => e x b = c).card := by
    have same (a : E) : a ∈ ((G.inc univ i).filter fun a => x a = c) ↔
        f a ∈ ((H.inc univ (v i)).filter fun b => e x b = c) := by
      have ec : e x (f a) = x a := by simp [e]
      rcases hf a with ⟨r,t⟩|⟨r,t⟩ <;> simp [inc,ec,r,t,or_comm]
    refine card_bij (fun a _ => f a) (fun a ha => (same _).mp ha)
      (fun _ _ _ _ k => f.injective k) ?_
    intro b hb; obtain ⟨a,rfl⟩ := f.surjective b
    exact ⟨a,(same a).mpr hb,rfl⟩
  have valid_eq (x : E → Bool) : G.valid univ x ↔ H.valid univ (e x) := by
    simp only [valid,mem_univ,forall_true_left,good,eq]
    constructor
    · intro q i; obtain ⟨j,rfl⟩ := v.surjective i; exact q j
    · intro q i; exact q (v i)
  unfold count
  refine card_bij (fun x _ => e x)
    (fun x k => mem_filter.mpr ⟨mem_univ _,(valid_eq x).mp (mem_filter.mp k).2⟩)
    (fun _ _ _ _ k => e.injective k) ?_
  intro y hy;obtain ⟨x,rfl⟩ := e.surjective y
  exact ⟨x,mem_filter.mpr ⟨mem_univ _,(valid_eq x).mpr (mem_filter.mp hy).2⟩,rfl⟩
end Stars.Host
