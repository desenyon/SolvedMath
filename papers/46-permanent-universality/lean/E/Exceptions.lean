module
public import E.Periods

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Filter
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {m n s B : ℕ}

def Cluster (W : AddSubgroup F) (B : ℕ) (A : Arr F (m+1) m) :=
  ∃ G : Finset (Fin (m+1)), m+1 ≤ G.card + B ∧ ∀ i ∈ G, co A i ∈ W

def Exceptional (B : ℕ) (A : Arr F (m+1) m) :=
  ∃ W : AddSubgroup F, W ≠ ⊤ ∧ Cluster W B A

theorem whole_group (e : Fin (B+1) × Fin s ↪ Fin n)
    (G : Finset (Fin n)) (h : n ≤ G.card + B) :
    ∃ i, ∀ j, e (i,j) ∈ G := by
  by_contra! u
  choose f hf using u
  let g (i) : ↥(univ \ G) := ⟨e (i,f i),mem_sdiff.mpr ⟨mem_univ _,hf i⟩⟩
  have inj : Injective g := fun i j w => congrArg Prod.fst (e.injective (congrArg Subtype.val w))
  have a := Fintype.card_le_of_injective g inj
  rw [Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ,
    Fintype.card_fin,Fintype.card_fin] at a
  omega

variable (M : Mix F) (odd : (2:F) ≠ 0)
include odd in
theorem cluster_rare (W : AddSubgroup F) (hw : W ≠ ⊤) (B : ℕ)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, ∀ L : Laws F (m+2) (m+1), Valid M L →
      pr (entries L) (Cluster W B) ≤ a := by
  let b := allot (Fin (B+1)) a
  let s := M.length b
  filter_upwards [co_rare M odd W hw (allot_pos (Fin (B+1)) ha),
    eventually_ge_atTop ((B+1)*s)] with m h hm
  intro L hL
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (α:=Fin (B+1) × Fin s) (β:=Fin (m+2))
    (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin];omega)
  let r (i : Fin (B+1)) : Row (m+2) s :=
    ⟨fun j => e (i,j),fun _ _ u => congrArg Prod.snd (e.injective u)⟩
  apply cover _ ha _ (fun i A => ∀ j, co A (r i j) ∈ W)
  · rintro A ⟨G,hG,t⟩
    obtain ⟨i,hi⟩ := whole_group e G hG
    exact ⟨i,fun j => t _ (hi j)⟩
  exact fun i => h L hL (r i)

include odd in
theorem exceptional_rare (B : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, ∀ L : Laws F (m+2) (m+1), Valid M L →
      pr (entries L) (Exceptional B) ≤ a := by
  let inst := groups F
  have u : ∀ᶠ m : ℕ in atTop, ∀ W : AddSubgroup F, ∀ L : Laws F (m+2) (m+1),
      Valid M L → pr (entries L) (fun A => W ≠ ⊤ ∧ Cluster W B A) ≤
        allot (AddSubgroup F) a := by
    apply eventually_all.mpr
    intro W
    have g := allot_pos (AddSubgroup F) ha
    by_cases h : W = ⊤
    · exact Eventually.of_forall fun _ L _ => by simpa [pr,h] using g.le
    filter_upwards [cluster_rare M odd W h B g] with m hm
    exact fun L hL => (pr_mono _ (fun _ t => t.2)).trans (hm L hL)
  filter_upwards [u] with m hm
  intro L hL
  exact cover _ ha _ (fun W A => W ≠ ⊤ ∧ Cluster W B A) (fun _ h => h) (fun W => hm W L hL)
