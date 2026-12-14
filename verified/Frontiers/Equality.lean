import Frontiers.Matrix

/-! Equality for arbitrary simple graphs, including the last edge deletion. -/
noncomputable section
namespace Four
open Finset Stars Stars.Host
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Host V E)

omit [Fintype E] in
lemma forced_red (s : Finset E) (e : E) (he : e ∈ s)
    (d : ∀ i, (G.inc (s.erase e) i).card = 5)
    (x : E → Bool) (h : G.valid4 s x) (i : V) (hi : i = G.a e ∨ i = G.b e) :
    reds (G.inc (s.erase e) i) x = if x e then 2 else 3 := by
  have mem : e ∉ G.inc (s.erase e) i :=
    fun a => (not_mem_erase e s) (mem_filter.mp a).1
  have inc : G.inc s i = insert e (G.inc (s.erase e) i) := by
    conv_lhs => rw [← insert_erase he,Host.inc,filter_insert,if_pos hi]
    rfl
  have a := h i (mem_univ _)
  have t := Host.split_card (G.inc (s.erase e) i) x
  rw [d] at t
  have r (b : Bool) : e ∉ (G.inc (s.erase e) i).filter (fun j => x j = b) :=
    fun k => mem (mem_filter.mp k).1
  rw [Host.good4,inc] at a
  unfold reds
  cases z : x e <;> simp [filter_insert,z,r] at a ⊢ <;> omega

omit [Fintype E] in
lemma equal_red (s : Finset E) (e : E) (he : e ∈ s)
    (d : ∀ i, (G.inc (s.erase e) i).card = 5)
    (x : E → Bool) (h : G.valid4 s x) :
    reds (G.inc (s.erase e) (G.a e)) x = reds (G.inc (s.erase e) (G.b e)) x := by
  rw [forced_red G s e he d x h _ (Or.inl rfl),forced_red G s e he d x h _ (Or.inr rfl)]

theorem last_edge (s : Finset E) (v : V) (hd : 6 ≤ (G.inc s v).card)
    (e : E) (he : e ∈ G.inc s v) (d : ∀ i, (G.inc (s.erase e) i).card = 5)
    (cov : Four.covered (G.nb (s.erase e)) (G.a e))
    (x : E → Bool) (hx : G.valid4 (s.erase e) x) :
    G.mass4 s < G.mass4 (s.erase e) := by
  have he' := (mem_filter.mp he).1
  have na : G.b e ∉ G.nb (s.erase e) (G.a e) := by
    intro f
    obtain ⟨b,hb,eq⟩ := mem_image.mp f
    have z := G.ends _ _ _ hb
    rw [eq] at z
    exact (mem_erase.mp (mem_filter.mp hb).1).1 (G.simple b e z)
  obtain ⟨y,hy,neq⟩ := repaint G _ d _ _ (G.loopless e).symm na cov x hx
  have no : ¬ G.valid4 s y := fun q => neq (equal_red G s e he' d y q)
  have no' : ¬ G.valid4 s (flip e y) := by
    intro q
    have z := equal_red G s e he' d (flip e y) q
    have m (i) : e ∉ G.inc (s.erase e) i :=
      fun a => (not_mem_erase e s) (mem_filter.mp a).1
    unfold reds at z
    simp only [filt_flip4 _ _ (m _) y true] at z
    exact neq z
  have point (w : E → Bool) : G.ind4 s w + G.ind4 s (flip e w) ≤ G.ind4 (s.erase e) w := by
    unfold ind4
    by_cases h : G.valid4 s w
    · have k : ¬ G.valid4 s (flip e w) :=
        fun k => force4 _ e he hd w (h v (mem_univ _)) (k v (mem_univ _))
      simp [k,h,G.drop_edge4 _ e _ h]
    · by_cases k : G.valid4 s (flip e w)
      · simp [k,h,G.drop_flip4 _ e _ k]
      · simp only [if_neg h, if_neg k,zero_add]; split <;> norm_num
  have r := av_lt point y (by simp [ind4,hy,no,no'])
  rw [av_add, av_flip e (G.ind4 s), ← two_mul] at r
  unfold mass4
  rw [show s.card = (s.erase e).card + 1 from (card_erase_add_one he').symm,
      pow_succ,mul_assoc]
  exact mul_lt_mul_of_pos_left r (by positivity)

theorem tight (s : Finset E) (eq : 384080 ^ Fintype.card V ≤ G.mass4 s ^ 10) :
    (∀ i, (G.inc s i).card = 5) ∧ ∀ i, Four.covered (G.nb s) i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : ∀ i, (G.inc s i).card ≤ 5
    · exact ⟨regular G _ h eq,reduced_blocks G _ h eq⟩
    push_neg at h
    obtain ⟨v,hv⟩ := h
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (G.inc s v).card by omega)
    have pos := eq.trans (pow_le_pow_left₀ (G.mass_nn4 _) (G.deletion4 s v hv e he) 10)
    obtain ⟨d,cov⟩ := ih (s.erase e) (erase_ssubset (mem_filter.mp he).1) pos
    have ex : ∃ x, G.valid4 (s.erase e) x := by
      by_contra! bad
      have z : G.mass4 (s.erase e) = 0 := by simp [mass4,av,ind4,bad]
      rw [z,zero_pow (by decide : (10:ℕ) ≠ 0)] at pos
      exact (not_lt_of_ge pos) (by positivity)
    obtain ⟨x,hx⟩ := ex
    have z := last_edge G s v hv e he d (cov _) x hx
    have b := eq.trans_lt (pow_lt_pow_left₀ z (G.mass_nn4 s) (by decide : (10:ℕ) ≠ 0))
    have r := subset_bound G (s.erase e) (fun i => (d i).le)
    have a := r.trans (prod_le_prod (fun i _ => by positivity)
      (fun i _ => num_bound _ (d i).le))
    rw [prod_const,card_univ] at a
    exact False.elim ((not_lt_of_ge a) b)

theorem equality :
    Palette.count Bool 3 G ^ 10 = 384080 ^ Fintype.card V ↔
      ∀ i, Four.covered (G.nb univ) i := by
  rw [← G.count4_eq]
  refine ⟨?_,G.all_blocks4 _ rfl⟩
  intro eq
  apply (tight G univ ?_).2
  rw [mass_univ4]
  exact_mod_cast eq.ge
end Four
