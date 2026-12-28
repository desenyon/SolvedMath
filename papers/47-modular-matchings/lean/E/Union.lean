module
public import E.Patterns

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Filter
open scoped Classical

variable {X J : Type} [Fintype X] [Fintype J] {a : ℝ}

def allot (J : Type) [Fintype J] (a : ℝ) := a / (size J + 1)

theorem allot_pos (J : Type) [Fintype J] (ha : 0 < a) : 0 < allot J a := by
  unfold allot size
  positivity

theorem cover (p : Dist X) (ha : 0 < a) (E : X → Prop) (B : J → X → Prop)
    (h : ∀ x, E x → ∃ j, B j x) (r : ∀ j, pr p (B j) ≤ allot J a) : pr p E ≤ a := by
  have w := pr_union p univ B
  apply le_trans _ ((w.trans (sum_le_card_nsmul _ _ _ (fun j _ => r j))).trans
    (show univ.card • allot J a ≤ a from ?_))
  · apply pr_mono
    intro x hx
    obtain ⟨j,hj⟩ := h x hx
    exact ⟨j,mem_univ _,hj⟩
  rw [nsmul_eq_mul,card_univ]
  have d := allot_pos J ha
  have h₁ : size J + 1 ≠ 0 := by unfold size; positivity
  have eq : (size J + 1) * allot J a = a := mul_div_cancel₀ _ h₁
  change size J * allot J a ≤ a
  linarith

theorem whole_group {B s : ℕ} (e : Fin (B+1) × Fin s ↪ X)
    (G : Finset X) (h : Fintype.card X ≤ G.card + B) :
    ∃ i, ∀ j, e (i,j) ∈ G := by
  by_contra! u
  choose f hf using u
  let g (i) : ↥(univ \ G) := ⟨e (i,f i),mem_sdiff.mpr ⟨mem_univ _,hf i⟩⟩
  have inj : Injective g := fun i j w => congrArg Prod.fst (e.injective (congrArg Subtype.val w))
  have a := Fintype.card_le_of_injective g inj
  rw [Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ,
    Fintype.card_fin] at a
  omega

variable {V R : Type} [Fintype V] [DecidableEq V] [CommRing R] [Fintype R]
  {M : Mix} {r m : ℕ} {U D : Finset V} {x : V} {W : AddSubgroup R}

theorem joint_group (ha : 0 < a) (d : Decays r W) (hx : x ∉ U)
    (cu : U.card = m*(r+2)+(r+2)) (p : Weights V (Dist R)) (hp : ∀ E, Allowed M (p E))
    (j : J → V) (hj : ∀ i, j i ∈ U) (inj : Injective j)
    (many : Fintype.card R ^ M.width (a/2) < Fintype.card J)
    (h : Bound M R (r+1) m (allot (J × J) (a/2))) :
    pr (joint p) (Together r W (insert x U) j) ≤ a := by
  let event (A : Weights V R) := a/2 ≤ pr (joint p)
    (fun X => Together r W (insert x U) j (expose x A X))
  have w : pr (joint p) event ≤ a/2 := by
    let B (z : J × J) (A : Weights V R) :=
      z.1 ≠ z.2 ∧ Clash r (m*(r+2)) W U (j z.1) (j z.2) A
    apply cover _ (half_pos ha) _ B
    · intro A H
      obtain ⟨i,l,t,g⟩ := force_pair M W A p hp j hj hx cu (half_pos ha) many H
      exact ⟨(i,l),t,g⟩
    intro z
    by_cases t : z.1 = z.2
    · simpa [B,pr,t] using (allot_pos (J × J) (half_pos ha)).le
    apply le_trans _ (clash_bound h d (D:=U) (by omega) p hp (hj z.1) (inj.ne t))
    exact pr_mono _ fun _ u => u.2
  rw [pr,block_sample p (fun E => x ∈ E)]
  calc
    _ ≤ avg (joint p) (fun A => ind (event A) + a/2) := by
      apply avg_le
      intro A
      by_cases e : event A
      · rw [yes e]
        exact (pr_le _ _).trans (le_add_of_nonneg_right (half_pos ha).le)
      rw [no e,zero_add]
      exact le_of_not_ge e
    _ ≤ _ := by
      rw [avg_add,avg_const]
      unfold pr at w
      linarith

theorem delete_other (ha : 0 < a) (d : Decays r W)
    (cd : D.card = (m+1)*(r+2)+1) (p : Weights V (Dist R)) (hp : ∀ E, Allowed M (p E))
    (j : J ↪ D) (many : Fintype.card R ^ M.width (a/2) < Fintype.card J)
    (room : Fintype.card J < D.card)
    (h : Bound M R (r+1) m (allot (J × J) (a/2))) :
    pr (joint p) (Together r W D (fun i => (j i).val)) ≤ a := by
  let f (i : J) := (j i).val
  have inj : Injective f := Subtype.val_injective.comp j.injective
  obtain ⟨x,hx,w⟩ := exists_mem_notMem_of_card_lt_card
    (show (univ.image f).card < D.card by rw [card_image_of_injective _ inj,card_univ];exact room)
  have hj (i) : f i ∈ D.erase x :=
    mem_erase.mpr ⟨fun e => w (mem_image.mpr ⟨i,mem_univ _,e⟩),(j i).property⟩
  have u := joint_group ha d (notMem_erase x D) (by rw [card_erase_of_mem hx,cd,
    Nat.add_sub_cancel,Nat.succ_mul]) p hp f hj inj many h
  rwa [insert_erase hx] at u
