module
public import E.Periods

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Filter
open scoped Classical
variable {V R : Type} [Fintype V] [DecidableEq V] [CommRing R] [Fintype R]

def Cluster (r : ℕ) (W : AddSubgroup R) (B : ℕ) (D : Finset V) (A : Weights V R) :=
  ∃ G : Finset ↥D, Fintype.card D ≤ G.card + B ∧ ∀ i ∈ G, co r D A i.val ∈ W

def Exceptional (r B : ℕ) (D : Finset V) (A : Weights V R) :=
  ∃ W : AddSubgroup R, Decays r W ∧ Cluster r W B D A

variable (M : Mix) (R : Type) [CommRing R] [Fintype R]
theorem cluster_rare (B : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (m r : ℕ), N ≤ m+r → ∀ W : AddSubgroup R, Decays r W →
      ∀ D : Finset V, D.card = (m+1)*(r+2)+1 → ∀ p : Weights V (Dist R),
        (∀ E, Allowed M (p E)) → pr (joint p) (Cluster r W B D) ≤ a := by
  let b := allot (Fin (B+1)) a
  let s := Fintype.card R ^ M.width (b/2) + 1
  have hb : 0 < b := allot_pos _ ha
  obtain ⟨N,u⟩ := decay M R (allot_pos (Fin s × Fin s) (half_pos hb))
  refine ⟨N+(B+1)*s+s,fun V _ _ m r h W hw D cd p hp => ?_⟩
  have t : m+r < D.card := by rw [cd]; nlinarith
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (α:=Fin (B+1) × Fin s) (β:=D)
    (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe];omega)
  let j (i : Fin (B+1)) : Fin s ↪ D :=
    ⟨fun k => e (i,k),fun _ _ w => congrArg Prod.snd (e.injective w)⟩
  apply cover _ ha _ (fun i => Together r W D (fun k => (j i k).val))
  · rintro A ⟨G,hG,v⟩
    obtain ⟨i,hi⟩ := whole_group e G hG
    exact ⟨i,fun k => v _ (hi k)⟩
  exact fun i => delete_other hb hw cd p hp (j i) (by rw [Fintype.card_fin];exact Nat.lt_succ_self _)
    (by rw [Fintype.card_fin];omega) (u _ _ (Nat.succ_pos _) (by omega))

abbrev groups : Fintype (AddSubgroup R) :=
  Fintype.ofInjective (fun W : AddSubgroup R => (W : Set R)) SetLike.coe_injective

theorem exceptional_rare (B : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (m r : ℕ), N ≤ m+r → ∀ D : Finset V, D.card = (m+1)*(r+2)+1 →
      ∀ p : Weights V (Dist R), (∀ E, Allowed M (p E)) → pr (joint p) (Exceptional r B D) ≤ a := by
  let inst := groups R
  have g := allot_pos (AddSubgroup R) ha
  obtain ⟨N,h⟩ := cluster_rare M R B g
  refine ⟨N,fun V _ _ m r hm D cd p hp => ?_⟩
  apply cover _ ha _ (fun W A => Decays r W ∧ Cluster r W B D A) (fun _ t => t)
  intro W
  by_cases hw : Decays r W
  · exact (pr_mono _ (fun _ t => t.2)).trans (h V m r hm W hw D cd p hp)
  simpa [pr,hw] using g.le
