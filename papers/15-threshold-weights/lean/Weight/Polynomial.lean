module

public import Weight.Chain

@[expose] public section
noncomputable section
namespace Weight
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {d : ℕ}

def mon (s : Finset V) (x : V → Bool) : ℝ := ∏ v ∈ s, bit (x v)

def mons (V : Type) [DecidableEq V] [Fintype V] (d : ℕ) : Finset (Finset V) :=
  univ.filter fun s => s.card ≤ d

@[simp] theorem mem_mons (s : Finset V) : s ∈ mons V d ↔ s.card ≤ d := by simp [mons]

abbrev Idx (V : Type) [DecidableEq V] [Fintype V] (d : ℕ) := ↥(mons V d)

def eval (V : Type) [DecidableEq V] [Fintype V] (d : ℕ) :
    (Idx V d → ℝ) →ₗ[ℝ] ((V → Bool) → ℝ) where
  toFun c x := ∑ i, c i * mon i.val x
  map_add' c e := by ext; simp [add_mul,sum_add_distrib]
  map_smul' a c := by ext; simp [mul_sum,mul_assoc]

def Poly (V : Type) [DecidableEq V] [Fintype V] (d : ℕ) :=
  LinearMap.range (eval V d)

theorem mon_mem {s : Finset V} (hc : s.card ≤ d) : mon s ∈ Poly V d := by
  let u : Idx V d := ⟨s,(mem_mons _).mpr hc⟩
  refine ⟨fun i => if i = u then 1 else 0,?_⟩
  ext x
  simp [eval,ite_mul,u]

def pt (s : Finset V) (v : V) : Bool := decide (v ∈ s)

omit [Fintype V] in
theorem pt_inj : Function.Injective (pt (V:=V)) := by
  intro s t h
  ext v
  simpa [pt] using congrFun h v

omit [Fintype V] in
theorem mon_pt (s t : Finset V) : mon s (pt t) = if s ⊆ t then 1 else 0 := by
  simp [mon,bit,pt,prod_boole,Finset.subset_iff]

theorem free_points {s : Finset (Finset V)} (hs : s ⊆ mons V d) :
    Free (Poly V d) (s.image pt) := by
  induction s using strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hne
    · simpa using free_empty (Poly V d)
    obtain ⟨t,ht,hmax⟩ := exists_max_image s Finset.card hne
    have he := ih (s.erase t) (erase_ssubset ht) ((erase_subset _ _).trans hs)
    have h0 : ∀ z ∈ (s.erase t).image pt, mon t z = 0 := by
      intro z hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      obtain ⟨hn,hu'⟩ := mem_erase.mp hu
      rw [mon_pt,ite_eq_right]
      exact fun h => hn (eq_of_subset_of_card_le h (hmax u hu')).symm
    have hh := he.add_sample (mon_mem (mem_mons t |>.mp (hs ht))) h0
      (x := pt t) (by simp [mon_pt])
    rwa [← image_insert,insert_erase ht] at hh

variable {G : Type} [DecidableEq G] [Fintype G] {k : G → ℕ}

theorem tensor_mem {u : Mode k} (hc : (groups u).card = d) :
    tensor u ∈ Poly (Slot k) d := by
  let t := groups u
  let T (g : G) := (univ : Finset (Finset (Fin (k g))))
  let f (g : G) (s : Finset (Fin (k g))) (x : Slot k → Bool) :=
    wal (label u g) s * bit (x ⟨g,s⟩)
  let v (p : ∀ g ∈ t, Finset (Fin (k g))) (i : ↥t) : Slot k := ⟨i.val,p i.val i.property⟩
  let a (p : ∀ g ∈ t, Finset (Fin (k g))) :=
    ∏ i ∈ t.attach, wal (label u i.val) (p i.val i.property)
  have he : tensor u = ∑ p ∈ t.pi T, a p • mon (t.attach.image (v p)) := by
    ext x
    rw [Finset.sum_apply]
    change ∏ g ∈ t, ∑ s ∈ T g, f g s x = _
    rw [prod_sum]
    apply sum_congr rfl
    intro p hp
    have hi : Function.Injective (v p) := fun i j h => Subtype.ext (congrArg Sigma.fst h)
    simp only [f,prod_mul_distrib,Pi.smul_apply,smul_eq_mul,a,mon,prod_image hi.injOn]
    rfl
  rw [he]
  apply Submodule.sum_mem
  intro p _
  apply Submodule.smul_mem
  apply mon_mem
  exact card_image_le.trans (by rw [card_attach];exact hc.le)

omit [Fintype G] in
theorem tensor_hidden {u : Mode k} (hu : Valid d u) {s : Mode k} (hs : s.card ≤ d)
    (hactive : groups s = groups u → Simple s → False) :
    tensor u (pt s) = 0 := by
  have hns : ¬groups u ⊆ groups s := by
    intro h
    have he := eq_of_subset_of_card_le h (card_image_le.trans (hs.trans hu.2.ge))
    apply hactive he.symm
    apply card_image_iff.mp
    exact le_antisymm card_image_le (hs.trans (show d ≤ (groups s).card by rw [← he,hu.2]))
  obtain ⟨g,hg,hn⟩ := not_subset.mp hns
  apply prod_eq_zero hg
  unfold factor
  apply sum_eq_zero
  intro i _
  have hi : Sigma.mk g i ∉ s := fun h => hn (mem_image_of_mem _ h)
  simp [bit,pt,hi]

def Saturated (l : List (Mode k)) : Prop :=
  ∀ u ∈ l, ∀ s : Mode k, groups s = groups u → Simple s → s ∈ l

omit [Fintype G] in
theorem Good.nodup {l : List (Mode k)} (h : Good d l) : l.Nodup := by
  induction l with
  | nil => simp
  | cons p l ih =>
    exact List.nodup_cons.mpr ⟨fun hp => h.ne hp rfl,ih h.tail⟩

theorem path_interpolation {l : List (Mode k)} (h : Good d l)
    (hn : l ≠ []) (hs : Saturated l) :
    Amplifies (Poly (Slot k) d) (Fintype.card (Idx (Slot k) d)) (l.map (gain d)).prod := by
  cases l with
  | nil => contradiction
  | cons p l =>
    let a := (p::l).toFinset
    have ha : a ⊆ mons (Slot k) d := by
      intro u hu
      have hv := h.1 u (List.mem_toFinset.mp hu)
      apply (mem_mons _).mpr
      rw [← hv.2,groups,card_image_iff.mpr hv.1]
    let b := mons (Slot k) d \ a
    have hb : b ⊆ mons (Slot k) d := sdiff_subset
    have hz (u : Mode k) (hu : u ∈ p::l) (x : Slot k → Bool) (hx : x ∈ b.image pt) :
        tensor u x = 0 := by
      obtain ⟨s,hs',rfl⟩ := mem_image.mp hx
      apply tensor_hidden (h.1 u hu) ((mem_mons _).mp (hb hs'))
      intro he hsi
      exact (mem_sdiff.mp hs').2 (List.mem_toFinset.mpr (hs u hu s he hsi))
    have hc : (b.image pt).card + (p::l).length = Fintype.card (Idx (Slot k) d) := by
      rw [card_image_of_injective _ pt_inj, ← List.toFinset_card_of_nodup h.nodup,
          Fintype.card_coe]
      exact card_sdiff_add_card_eq_card ha
    rw [← hc]
    exact amplify h (fun u hu => tensor_mem (h.1 u hu).2) (free_points hb) hz

end Weight
