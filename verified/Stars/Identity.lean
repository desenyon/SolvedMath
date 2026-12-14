import Stars.Transform
import Stars.Count

noncomputable section
namespace Stars.Host
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : Host V E)

lemma av_cast {A : Type} [Fintype A] (f : A → ℝ) :
    (↑(av f) : ℂ) = av (fun i : A => (↑(f i) : ℂ)) := by simp [av]

def half (s : Finset E) (t : ℂ) (x : E → Bool) (y : V → Bool) :=
  ∏ i, ∏ e ∈ G.inc s i, kernel t (G.inc s i).card (x e) (y i)

omit [Fintype E] in
lemma vertices (s : Finset E) (h : ∀ i, (G.inc s i).card ≤ 3) (t : ℂ) (ht : t^2 = -1/3)
    (x : E → Bool) :
    (G.ind s x : ℂ) = (↑(∏ i, G.coeff s i) : ℂ) * av (G.half s t x) := by
  rw [G.ind_eq]
  push_cast
  unfold half
  rw [av_pi (fun i b => ∏ e ∈ G.inc s i, kernel t (G.inc s i).card (x e) b),
      ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simpa [coeff,apply_ite Complex.ofReal] using Kvertex t ht _ (h i) x

lemma edges (s : Finset E) (t : ℂ) (ht : t^2 = -1/3) (y : V → Bool) :
    av (fun x => G.half s t x y) =
      (↑(∏ e ∈ G.core s, wt (y (G.a e)) (y (G.b e))) : ℂ) := by
  let k (e : E) (c : Bool) := kernel t (G.inc s (G.a e)).card c (y (G.a e)) *
    kernel t (G.inc s (G.b e)).card c (y (G.b e))
  have eq (x : E → Bool) : G.half s t x y = ∏ e ∈ s, k e (x e) :=
    G.incidence s (fun i e => kernel t (G.inc s i).card (x e) (y i))
  simp_rw [eq]
  rw [av_sub s k,Complex.ofReal_prod,core,prod_filter]
  exact prod_congr rfl (fun e _ => Kedge t ht _ _ _ _)

theorem identity (s : Finset E) (h : ∀ i, (G.inc s i).card ≤ 3) :
    av (G.ind s) = (∏ i, G.coeff s i) * Z (G.core s) G.a G.b := by
  obtain ⟨t,ht⟩ := choose_t
  apply Complex.ofReal_injective
  rw [av_cast,Complex.ofReal_mul,Z,av_cast]
  simp_rw [G.vertices s h t ht]
  rw [av_mul, av_swap (G.half s t)]
  simp_rw [G.edges s t ht]
end Stars.Host
