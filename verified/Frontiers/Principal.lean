import Frontiers.Signed
import Frontiers.Deficits
/-! Signed determinant bounds on every induced vertex set, with the
original graph degrees as the normalization, including the empty set. -/
noncomputable section
namespace Ice
open Stars Real Matrix Finset
variable {V E : Type} [DecidableEq V] [Fintype E] (G : Host V E)

def signedPart (S : Finset V) (σ : V → V → ℝ) : Matrix S S ℝ :=
  Matrix.of fun i j => σ i.val j.val * Palette.adjacent G i.val j.val

lemma adj_sym (i j : V) : Palette.adjacent G i j = Palette.adjacent G j i := by
  have iff : i ∈ G.nb univ j ↔ j ∈ G.nb univ i :=
    ⟨G.neigh_symm _ _ _,G.neigh_symm _ _ _⟩
  simp only [Palette.adjacent,iff]

lemma adj_degree (S : Finset V) (i : V) :
    (∑ j : S, Palette.adjacent G i j.val) ≤ D G i := by
  simp_rw [adj_sym G i]
  rw [← sum_subtype S (fun j => Iff.rfl) (fun j => Palette.adjacent G j i)]
  simp only [Palette.adjacent,sum_boole,D,degree]
  have h : S.filter (fun j => j ∈ G.nb univ i) ⊆ G.nb univ i :=
    fun _ h => (mem_filter.mp h).2
  exact_mod_cast (card_le_card h).trans (G.nb_le _ _)

theorem principal (hd : ∀ i, 0 < degree G i) (S : Finset V) (σ : V → V → ℝ)
    (sym : ∀ i j, σ i j = σ j i) (unit : ∀ i j, |σ i j| = 1) :
    let d := fun i : S => D G i.val
    let B := normAdj (signedPart G S σ) d
    0 < (1-B).det ∧ -log (1-B).det ≤ 2 * ∑ i, w (d i)/d i := by
  let A : Matrix S S ℝ := Matrix.of fun i j => Palette.adjacent G i.val j.val
  refine signed A _ _ ?_ (fun i j => adj_sym G i j) ?_
    (fun i => adj_degree G S i) ?_ ?_ ?_
  · intro i; unfold D;exact_mod_cast (show 1 ≤ degree G i from hd i)
  · intro i j; simp only [A,of_apply,Palette.adjacent];split <;> simp
  · intro i; simp [A,Palette.adjacent,Four.loop]
  · intro i j;simp only [signedPart,of_apply,sym i.val j.val,adj_sym G i.val j.val]
  · intro i j;simp only [A,signedPart,of_apply,abs_mul,unit,one_mul,Palette.adjacent];split <;> norm_num
end Ice
