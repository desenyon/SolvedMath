module
public import E.Decay

@[expose] public section
noncomputable section
namespace Expo
open Finset Function
open scoped Classical

variable {V R I J Y : Type} [Fintype V] [DecidableEq V] [CommRing R] [Fintype R]
    [Fintype I] [Fintype J] [Fintype Y] [AddCommGroup Y] (M : Mix)

def Mix.width (d : ℝ) := M.bound (d/2) + ⌈1 / (d/2)⌉₊

theorem patterns (p : V → Dist R) (hp : ∀ i, Allowed M (p i))
    (g : (V → R) → J → Y) (v : I → J → Y) {f : I → V} (hf : Injective f)
    (step : ∀ i x a, g (update x (f i) (a+1)) = g (update x (f i) a) + v i)
    {d : ℝ} (hd : 0 < d) (large : d ≤ mass (joint p) g 0)
    (many : Fintype.card Y ^ M.width d < Fintype.card J) :
    ∃ j k, j ≠ k ∧ ∀ i, v i j = v i k := by
  obtain ⟨G,hG,u⟩ := pull M p g (half_pos hd) hf
  let T := univ.filter fun z => d/2 ≤ mass (joint p) g z
  have ht : T.card ≤ ⌈1 / (d/2)⌉₊ := by
    have a : (T.card:ℝ) * (d/2) ≤ 1 := calc
      _ = ∑ _ ∈ T, d/2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ z ∈ T, mass (joint p) g z := sum_le_sum fun z hz => (mem_filter.mp hz).2
      _ ≤ 1 := (sum_mass _ _ _).le.trans (pr_le _ _)
    exact Nat.cast_le (α:=ℝ) |>.mp (((le_div_iff₀ (half_pos hd)).mpr a).trans (Nat.le_ceil _))
  let S := (univ \ G).image v ∪ T
  have hs : S.card ≤ M.width d := by
    apply (card_union_le _ _).trans
    refine Nat.add_le_add (card_image_le.trans ?_) ht
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  have h (i : I) : v i ∈ S := by
    by_cases hi : i ∈ G
    · have a := smooth M p g hp (half_pos hd) (u i hi) _ (step i) 0
      rw [zero_add] at a
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by linarith [(abs_le.mp a).1]⟩)
    exact mem_union_left _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _,hi⟩))
  let r (j : J) (s : S) := s.val j
  have lt : Fintype.card (S → Y) < Fintype.card J := by
    rw [Fintype.card_fun,Fintype.card_coe]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right Fintype.card_pos hs) many
  obtain ⟨j,k,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt r lt
  exact ⟨j,k,ne,fun i => congrFun eq ⟨v i,h i⟩⟩

variable {r s m : ℕ} (W : AddSubgroup R) (A : Weights V R) {x : V}
    {D U : Finset V}

omit [Fintype R] in
theorem dual {I : Finset V} (t : I ⊆ U) {j : V} (hj : j ∈ U) :
    coef r W A I (U.erase j) = cell r W A j (U \ I) := by
  have b : I ⊆ U.erase j ↔ j ∉ I := by
    exact ⟨fun a c => notMem_erase _ _ (a c),fun h y hy =>
      mem_erase.mpr ⟨fun e => h (e ▸ hy),t hy⟩⟩
  simp only [coef,cell,b,mem_sdiff,hj,true_and]
  by_cases e : j ∈ I
  · simp [e]
  rw [erase_sdiff_distrib,erase_eq_of_notMem e]

def co (r : ℕ) (D : Finset V) (A : Weights V R) (i : V) := pm (r+2) A (D.erase i)

def Together (r : ℕ) (W : AddSubgroup R) (D : Finset V) (j : J → V) (A : Weights V R) :=
  ∀ a, co r D A (j a) ∈ W

theorem force_pair (p : Weights V (Dist R)) (hp : ∀ i, Allowed M (p i))
    (j : J → V) (hj : ∀ a, j a ∈ U) (hx : x ∉ U)
    (cu : U.card = s+(r+2)) {d : ℝ} (hd : 0 < d)
    (many : Fintype.card R ^ M.width d < Fintype.card J)
    (large : d ≤ pr (joint p) (fun X => Together r W (insert x U) j (expose x A X))) :
    ∃ a b, a ≠ b ∧ Clash r s W U (j a) (j b) A := by
  let g (X : Weights V R) (a : J) := tag W (co r (insert x U) (expose x A X) (j a))
  let v (I : ↥(U.powersetCard (r+1))) (a : J) := coef r W A I.val (U.erase (j a))
  let f (I : ↥(U.powersetCard (r+1))) := insert x I.val
  have h (I : ↥(U.powersetCard (r+1))) : x ∉ I.val :=
    fun t => hx ((mem_powersetCard.mp I.property).1 t)
  have hf : Injective f := fun i k e => Subtype.ext (same_insert (h i) (h k) e)
  have step (I X a) : g (update X (f I) (a+1)) = g (update X (f I) a) + v I := by
    funext b
    have eq : (insert x U).erase (j b) = insert x (U.erase (j b)) := by
      ext y
      by_cases e : y=x
      · simp [e,show x ≠ j b from fun t => hx (t.symm ▸ hj b)]
      simp [e]
    simp only [g,v,co,eq,Pi.add_apply,f]
    exact expose_step W A X (fun t => hx (mem_of_mem_erase t)) (h I)
      (mem_powersetCard.mp I.property).2 a
  have u : d ≤ mass (joint p) g 0 := large.trans (pr_mono _ fun _ t =>
    funext fun a => (tag_zero _ _).mpr (t a))
  have w : Fintype.card (R ⧸ W) ≤ Fintype.card R :=
    Fintype.card_le_of_surjective _ (QuotientAddGroup.mk'_surjective W)
  obtain ⟨a,b,ne,e⟩ := patterns M p hp g v hf step hd u
    (lt_of_le_of_lt (Nat.pow_le_pow_left w _) many)
  refine ⟨a,b,ne,?_⟩
  intro T t ct
  let I : ↥(U.powersetCard (r+1)) := ⟨U \ T,mem_powersetCard.mpr
    ⟨sdiff_subset,by rw [card_sdiff_of_subset t,cu,ct];omega⟩⟩
  have z := e I
  simp only [v,I,dual W A sdiff_subset (hj _),Finset.sdiff_sdiff_eq_self t] at z
  exact z
