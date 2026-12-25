module

public import Weight.Path

@[expose] public section
noncomputable section
namespace Weight
open Finset
variable {G : Type} [DecidableEq G] [Fintype G] {k : G → ℕ} {d : ℕ}
variable {P : Submodule ℝ ((Slot k → Bool) → ℝ)}

/-- Continue a triangular family from a prescribed initial value. -/
theorem propagate {l : List (Mode k)} {p : Mode k} (h : Good d (p::l))
    (hm : ∀ u ∈ l, tensor u ∈ P)
    {s : Finset (Slot k → Bool)} (hs : Free P s)
    (hz : ∀ u ∈ l, ∀ z ∈ s, tensor u z = 0)
    {f : (Slot k → Bool) → ℝ} (hf : f ∈ P) {a : ℝ}
    (hp : ∀ t, transfer p t f = a * transfer p t (tensor p))
    (hu : ∀ u ∈ l, ∀ t, transfer u t f = 0) :
    ∃ (r : Finset (Slot k → Bool)) (q : (Slot k → Bool) → ℝ),
      s ⊆ r ∧ r.card = s.card + l.length ∧ Free P r ∧ q ∈ P ∧
      (∀ z ∈ s, q z = f z) ∧ (∀ z ∈ r, z ∉ s → q z = 0) ∧
      ∃ x, (|a| * pivot p) * ((p::l).map (gain d)).prod ≤ |q x| := by
  induction l generalizing p s f a with
  | nil =>
    refine ⟨s,f,Subset.rfl,by simp,hs,hf,fun _ _ => rfl,fun z h1 h2 => (h2 h1).elim,?_⟩
    obtain ⟨e,he⟩ := transfer_bound p p f a h.front.2 (by rw [hp, transfer_on])
    exact ⟨test p p e,by simpa using he⟩
  | cons t l ih =>
    obtain ⟨e,he⟩ := transfer_bound p t f a h.front.2 (by rw [hp, transfer_on])
    have hd := (h.2.2 [] p t l rfl).1
    have hn : tensor t (test p t e) ≠ 0 := by
      apply abs_pos.mp
      rw [diag_test p t e hd]
      unfold pivot
      positivity
    obtain ⟨b,hne,hs',hf',h0,hprev,hb⟩ :=
      extend_zero hs (hm t List.mem_cons_self) (hz t List.mem_cons_self) hf hn
    rw [diag_test p t e hd] at hb
    have ha (u : Mode k) (hmu : u ∈ l) (z : Slot k → Bool)
        (hzz : z ∈ insert (test p t e) s) : tensor u z = 0 := by
      rcases mem_insert.mp hzz with rfl|hin
      · exact h.hide hmu e
      · exact hz u (List.mem_cons_of_mem _ hmu) z hin
    obtain ⟨r,q,hr,hc,hrf,hq,h1,h2,x,hx⟩ := ih h.tail
      (fun u hmu => hm u (List.mem_cons_of_mem _ hmu)) hs' ha hf' (a := b)
      (by intro v; rw [transfer_add,hu t List.mem_cons_self,zero_add])
      (by
        intro u hmu v
        have hv := h.tail.1 u (List.mem_cons_of_mem _ hmu)
        rw [transfer_add,hu u (List.mem_cons_of_mem _ hmu),
          transfer_off v hv.1 h.tail.front.1 (hv.2.trans h.tail.front.2.symm)
            (h.tail.ne hmu),mul_zero,add_zero])
    refine ⟨r,q,(subset_insert _ _).trans hr,?_,hrf,hq,?_,?_,x,?_⟩
    · rw [hc,card_insert_of_notMem hne,List.length_cons]
      omega
    · exact fun z hz' => (h1 z (mem_insert_of_mem hz')).trans (hprev z hz')
    · intro z hzr hzs
      by_cases heq : z = test p t e
      · subst z
        exact (h1 _ (mem_insert_self _ _)).trans h0
      · exact h2 z hzr (by simp [heq,hzs])
    · rw [List.map_cons,List.prod_cons,← mul_assoc]
      apply le_trans _ hx
      apply mul_le_mul_of_nonneg_right (he.trans_eq hb.symm)
      apply List.prod_nonneg
      intro w hw
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hw
      exact (gain_pos d u).le

/-- A full set of interpolation points with a large response elsewhere. -/
def Amplifies {X : Type} (P : Submodule ℝ (X → ℝ)) (N : ℕ) (L : ℝ) : Prop :=
  ∃ (s : Finset X) (z x : X) (q : X → ℝ), s.card = N ∧ Free P s ∧ z ∈ s ∧
    q ∈ P ∧ q z = 1 ∧ (∀ y ∈ s, y ≠ z → q y = 0) ∧ L ≤ |q x|

theorem amplify {p : Mode k} {l : List (Mode k)} (h : Good d (p::l))
    (hm : ∀ u ∈ p::l, tensor u ∈ P)
    {s : Finset (Slot k → Bool)} (hs : Free P s)
    (hz : ∀ u ∈ p::l, ∀ z ∈ s, tensor u z = 0) :
    Amplifies P (s.card + (p::l).length) ((p::l).map (gain d)).prod := by
  let e : G → Bool := fun _ => false
  let x := test (∅ : Mode k) p e
  have hd : Disjoint (groups (∅ : Mode k)) (groups p) := by simp [groups]
  have he : |tensor p x| = pivot p := diag_test _ _ _ hd
  have hn : tensor p x ≠ 0 := abs_pos.mp (by rw [he]; unfold pivot; positivity)
  have hp := hm p List.mem_cons_self
  have hpx := hz p List.mem_cons_self
  have hx : x ∉ s := fun ha => hn (hpx _ ha)
  let a := (tensor p x)⁻¹
  have hnext (u : Mode k) (hu : u ∈ l) (y : Slot k → Bool) (hy : y ∈ insert x s) :
      tensor u y = 0 := by
    rcases mem_insert.mp hy with rfl|hin
    · by_contra hne
      obtain ⟨hsub,_,hh⟩ := visible hd hne
      simp only [groups,Finset.image_empty,empty_union] at hsub
      have hv := h.1 u (List.mem_cons_of_mem _ hu)
      exact h.later hu (hh (eq_of_subset_of_card_le hsub (h.front.2.trans hv.2.symm).le))
    · exact hz u (List.mem_cons_of_mem _ hu) _ hin
  obtain ⟨r,q,hr,hc,hrf,hq,h1,h2,w,hw⟩ := propagate h
    (fun u hu => hm u (List.mem_cons_of_mem _ hu)) (hs.add_sample hp hpx hn)
    hnext (P.smul_mem a hp) (a := a)
    (by
      intro t
      simp only [transfer,Pi.smul_apply,smul_eq_mul,mul_sum]
      apply sum_congr rfl
      intro _ _
      ring)
    (by
      intro u hu t
      have hv := h.1 u (List.mem_cons_of_mem _ hu)
      have h0 := transfer_off t hv.1 h.front.1 (hv.2.trans h.front.2.symm) (h.ne hu)
      rw [← zero_add (a • tensor p), transfer_add, h0]
      simp [transfer])
  refine ⟨r,x,w,q,?_,hrf,hr (mem_insert_self _ _),hq,?_,?_,?_⟩
  · rw [hc,card_insert_of_notMem hx,List.length_cons]; omega
  · rw [h1 x (mem_insert_self _ _)]
    exact inv_mul_cancel₀ hn
  · intro y hyr hyx
    by_cases hy : y ∈ s
    · rw [h1 y (mem_insert_of_mem hy), Pi.smul_apply, hpx y hy,smul_zero]
    · exact h2 _ hyr (by simp [hy,hyx])
  · have ha : |a| * pivot p = 1 := by
      rw [← he,← abs_mul,show a * tensor p x = 1 from inv_mul_cancel₀ hn,abs_one]
    rwa [ha,one_mul] at hw

end Weight
