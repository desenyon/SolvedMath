module
public import E.Compress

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

variable {F : Type} [Field F] [Fintype F] {M : Mix F} {W : AddSubgroup F}
    {n m k : ℕ}

def Rare (M : Mix F) (k : ℕ) (W : AddSubgroup F) :=
  ∀ a : ℝ, 0 < a → ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, m+k=n →
    ∀ L : Laws F n m, Valid M L → pr (entries L) (InAll W) ≤ a

def Clash (W : AddSubgroup F) (A : Arr F n m) (i j : Fin n) :=
  i ≠ j ∧ ∀ r, feat A i r - feat A j r ∈ W

theorem rare_clash (h : Rare M k W) (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, ∀ n, m+k+1=n → ∀ L : Laws F n m, Valid M L →
      ∀ i j, pr (entries L) (fun A => Clash W A i j) ≤ a := by
  filter_upwards [h _ ha,eventually_ge_atTop 1] with m u hm
  intro n d L hL i j
  obtain ⟨s,rfl⟩ : ∃ s, n = s+2 := ⟨n-2,by omega⟩
  by_cases w : i = j
  · simpa [pr,Clash,w] using ha.le
  obtain ⟨e,he,he'⟩ := pair_perm w
  have g := u (s+1) (by omega) (mergeL e L) (merge_valid e hL)
  rw [pr,← merge_avg] at g
  refine le_trans ?_ g
  apply pr_mono
  intro A t
  apply merge_mem
  rw [he,he']
  exact t.2

theorem lift_bound (h : Rare M k W) (ha : 0 < a) (s : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ n, m+k+1=n → ∀ L : Laws F n (m+1), Valid M L →
      ∀ (E : Arr F n (m+1) → Prop) (r : Fin s → Fin n),
      (∀ A : Arr F n m, a/2 ≤ pr (joint (L 0)) (fun x => E (add x A)) →
        ∃ i j, Clash W A (r i) (r j)) → pr (entries L) E ≤ a := by
  filter_upwards [rare_clash h (allot_pos (Fin s × Fin s) (half_pos ha))] with m u
  intro n d L hL E r t
  let high (A : Arr F n m) := a/2 ≤ pr (joint (L 0)) (fun x => E (add x A))
  have b : pr (entries (rest L)) high ≤ a/2 := by
    apply cover _ (half_pos ha) _ (fun ij : Fin s × Fin s => fun A => Clash W A (r ij.1) (r ij.2))
    · intro A hA
      obtain ⟨i,j,hij⟩ := t A hA
      exact ⟨(i,j),hij⟩
    exact fun _ => u n d (rest L) (rest_valid hL) _ _
  rw [pr,split_entries]
  calc
    _ ≤ avg (entries (rest L)) (fun A => ind (high A) + a/2) := by
      apply avg_le
      intro A
      by_cases p : high A
      · rw [yes p]
        exact (pr_le _ _).trans (le_add_of_nonneg_right (half_pos ha).le)
      rw [no p,zero_add]
      exact le_of_not_ge p
    _ ≤ _ := by
      rw [avg_add,avg_const]
      unfold pr at b
      linarith
