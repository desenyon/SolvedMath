module
public import E.Rectangle

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Filter
open scoped Classical
variable {F : Type} [Field F] {m : ℕ}

def co (A : Arr F (m+1) m) (i : Fin (m+1)) := pm (add (basisAt i) A)

theorem co_update (A : Arr F (m+1) m) (i : Fin (m+1)) (x : V F (m+1)) (a b : F) :
    pm (add (update x i (a+b)) A) = pm (add (update x i a) A) + b * co A i :=
  minor_update A x i a b id

theorem co_rep (r : Row (m+1) m) : ∃ j, ∀ A : Arr F (m+1) m, minor A r = co A j := by
  obtain ⟨j,hj⟩ := outside (Nat.lt_succ_self _) r
  let e := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (add_inj r.injective hj))
  refine ⟨j,fun A => ?_⟩
  rw [← basis_head A hj]
  exact pm_rows _ e

def cross (A : Arr F (m+2) m) (i j : Fin (m+2)) := co (add (basisAt i) A) j

theorem cross_symm (A : Arr F (m+2) m) (i j : Fin (m+2)) : cross A i j = cross A j i :=
  minor_flip A (basisAt j) (basisAt i) id

theorem co_steps (A : Arr F (m+2) m) {s : ℕ} (r : Fin s → Fin (m+2)) :
    LinearSteps (fun x j => co (add x A) (r j)) (fun i j => cross A i (r j)) := by
  have w (x : V F (m+2)) (j) :
      co (add x A) j = pm (add x (add (basisAt j) A)) :=
    minor_flip A (basisAt j) x id
  intro i x a b j
  dsimp only
  rw [w,w,co_update,cross_symm]
  rfl

theorem cross_agree (A : Arr F (m+2) m) {i j : Fin (m+2)} (W : AddSubgroup F)
    (h : ∀ l, cross A l i - cross A l j ∈ W) :
    ∀ r, feat A i r - feat A j r ∈ W := by
  intro r
  obtain ⟨l,hl⟩ := co_rep (F:=F) r
  have u := h l
  rw [cross_symm A l i,cross_symm A l j] at u
  unfold feat out
  rw [hl,hl]
  exact u

variable [Fintype F] (M : Mix F)
def Mix.length (d : ℝ) := Fintype.card F ^ M.width (d/2) + 1

theorem co_rare (odd : (2:F) ≠ 0) (W : AddSubgroup F) (hw : W ≠ ⊤)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, ∀ L : Laws F (m+2) (m+1), Valid M L →
      ∀ r : Row (m+2) (M.length a),
      pr (entries L) (fun A => ∀ j, co A (r j) ∈ W) ≤ a := by
  have h := rectangle M odd (show 0 < (1:ℕ) by decide) _ (pre_proper M W hw)
  filter_upwards [lift_bound h ha (M.length a)] with m u
  intro L hL r
  apply u _ rfl L hL _ r
  intro A t
  have g : a/2 ≤ pr (joint (L 0)) (Small W (fun x j => co (add x A) (r j))) := t
  obtain ⟨j,k,jk,hjk⟩ := dual_compress M W _ _ _ (hL 0) (co_steps A r) (half_pos ha) g
    (by rw [Fintype.card_fin];exact Nat.lt_succ_self _)
  exact ⟨j,k,r.injective.ne jk,cross_agree A _ hjk⟩
