module

public import Weight.Walsh

@[expose] public section
noncomputable section
namespace Weight
open Finset
variable {G : Type} [DecidableEq G] {k : G → ℕ}

abbrev Slot (k : G → ℕ) := Σ g, Finset (Fin (k g))
abbrev Mode (k : G → ℕ) := Finset (Slot k)

def groups (t : Mode k) : Finset G := t.image Sigma.fst

def label (t : Mode k) (g : G) : Finset (Fin (k g)) :=
  univ.biUnion fun a : Finset (Fin (k g)) => if Sigma.mk g a ∈ t then a else ∅

def Simple (t : Mode k) : Prop := Set.InjOn Sigma.fst (t : Set (Slot k))

theorem label_eq {t : Mode k} (ht : Simple t) {g : G} {a : Finset (Fin (k g))}
    (ha : Sigma.mk g a ∈ t) : label t g = a := by
  unfold label
  ext i
  rw [mem_biUnion]
  constructor
  · rintro ⟨b,_,hi⟩
    by_cases hb : Sigma.mk g b ∈ t
    · have he : b = a := eq_of_heq (Sigma.mk.inj (ht hb ha rfl)).2
      simpa [hb,he,ha] using hi
    · simp [hb] at hi
  · exact fun h => ⟨a,mem_univ a,by simpa [ha]⟩

theorem mem_label {t : Mode k} (ht : Simple t) {g : G} (hg : g ∈ groups t) :
    Sigma.mk g (label t g) ∈ t := by
  obtain ⟨⟨i,a⟩,hi,he⟩ := mem_image.mp hg
  change i = g at he
  subst i
  rwa [label_eq ht hi]

theorem mode_eq {t u : Mode k} (ht : Simple t) (hu : Simple u)
    (he : groups t = groups u) (h : ∀ g ∈ groups t, label t g = label u g) : t = u := by
  ext ⟨g,a⟩
  constructor
  · intro ha
    have hg : g ∈ groups t := mem_image_of_mem _ ha
    rw [← label_eq ht ha,h g hg]
    exact mem_label hu (he ▸ hg)
  · intro ha
    have hg : g ∈ groups t := he.symm ▸ (show g ∈ groups u from mem_image_of_mem _ ha)
    rw [← label_eq hu ha,← h g hg]
    exact mem_label ht hg

def Below (u t : Mode k) : Prop :=
  groups u = groups t ∧ ∀ g ∈ groups u, label u g ⊆ label t g

def bit (v : Bool) : ℝ := if v then 1 else 0

def factor (u : Mode k) (g : G) (x : Slot k → Bool) : ℝ :=
  ∑ s, wal (label u g) s * bit (x ⟨g,s⟩)

def tensor (u : Mode k) (x : Slot k → Bool) : ℝ :=
  ∏ g ∈ groups u, factor u g x

def test (p t : Mode k) (e : G → Bool) (v : Slot k) : Bool :=
  if v.1 ∈ groups p then decide (probe (label p v.1) (e v.1) v.2 = 1)
  else if v.1 ∈ groups t then decide (label t v.1 ⊆ v.2)
  else false

theorem test_left (p t : Mode k) (e : G → Bool) {g : G} (hg : g ∈ groups p)
    (s : Finset (Fin (k g))) :
    bit (test p t e ⟨g,s⟩) = probe (label p g) (e g) s := by
  rcases probe_bit (label p g) (e g) s with h|h <;> simp [test,bit,hg,h]

theorem test_right (p t : Mode k) (e : G → Bool) {g : G}
    (hg : g ∈ groups t) (hd : Disjoint (groups p) (groups t)) (s : Finset (Fin (k g))) :
    bit (test p t e ⟨g,s⟩) = cone (label t g) s := by
  simp [test,bit,hg,disjoint_right.mp hd hg,cone]

theorem visible {p t u : Mode k} {e : G → Bool} (hd : Disjoint (groups p) (groups t))
    (hne : tensor u (test p t e) ≠ 0) :
    groups u ⊆ groups p ∪ groups t ∧
    (groups u = groups p → Below u p) ∧ (groups u = groups t → Below u t) := by
  have h (g : G) (hg : g ∈ groups u) : factor u g (test p t e) ≠ 0 :=
    fun h0 => hne (prod_eq_zero hg h0)
  refine ⟨?_, fun he => ⟨he,?_⟩,fun he => ⟨he,?_⟩⟩
  · intro g hg
    by_contra hn
    rw [mem_union,not_or] at hn
    exact h g hg (by simp [factor, test,hn.1,hn.2,bit])
  · intro g hg
    by_contra hn
    apply h g hg
    unfold factor
    simp_rw [test_left p t e (show g ∈ groups p from he ▸ hg)]
    exact probe_zero _ _ _ hn
  · intro g hg
    by_contra hn
    apply h g hg
    unfold factor
    simp_rw [test_right p t e (show g ∈ groups t from he ▸ hg) hd]
    exact cone_zero _ _ hn

def pivot (t : Mode k) : ℝ := (2:ℝ) ^ (∑ g ∈ groups t, (k g - (label t g).card))

theorem diag_test (p t : Mode k) (e : G → Bool) (hd : Disjoint (groups p) (groups t)) :
    |tensor t (test p t e)| = pivot t := by
  unfold tensor pivot
  rw [Finset.abs_prod,← prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro g hg
  unfold factor
  simp_rw [test_right p t e hg hd,cone_diag,Fintype.card_fin]

end Weight
