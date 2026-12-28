module
public import E.Coins

@[expose] public section
noncomputable section
namespace Expo
open Finset Function
open scoped Classical
variable {V R : Type} [Fintype V] [DecidableEq V] [CommRing R] [Fintype R]

abbrev edges (V : Type) [Fintype V] (d : ℕ) := (univ : Finset V).powersetCard d

def number {d : ℕ} (H : ↥(edges V d) → Bool) :=
  (univ.filter (fun P : Finset (Finset V) =>
    (∀ E ∈ P, ∃ h : E ∈ edges V d, H ⟨E,h⟩ = true) ∧ (∀ x, ∃! E, E ∈ P ∧ x ∈ E))).card

omit [Fintype R] in
theorem count_eq (d : ℕ) (x : Finset V → Bool) :
    pm d (fun E => bit R (x E)) univ =
      (number (d:=d) (fun E : edges V d => x E.val) : R) := by
  let S := (family d (univ : Finset V)).filter fun P => ∀ E ∈ P, x E = true
  have t : pm d (fun E => bit R (x E)) univ = (S.card : R) := by
    rw [← sum_boole]
    unfold pm
    apply sum_congr rfl
    intro P _
    simp only [bit,prod_ite_zero,prod_const_one]
  rw [t,number]
  congr 2
  ext P
  simp [S,in_family,Perfect,edges]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨fun E h => ⟨a E h,c E h⟩,b⟩,
    fun ⟨a,b⟩ => ⟨⟨fun E h => (a E h).1,b⟩,fun E h => (a E h).2⟩⟩

theorem distribution (p : Finset V → Dist Bool) (d : ℕ) (z : R) :
    mass (joint fun E => law R (p E)) (fun A => pm d A univ) z =
      ∑ H : ↥(edges V d) → Bool, (∏ i, (p i.val).wt (H i)) * ind ((number H : R) = z) := by
  unfold mass pr
  rw [← push_joint p _ (fun _ => bit R) (fun _ _ => rfl) (fun A => ind (pm d A univ = z))]
  simp only [count_eq]
  rw [by_points (joint p) (fun x (i : edges V d) => x i.val)
    (fun H => ind ((number H : R) = z))]
  simp only [restrict_mass]
