module
public import Higher.Triples
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace Higher
open Finset

def score (L : ℕ) : Letter → ℤ
  | none => 0
  | some i => (-2)^(min i L)

variable {D L : ℕ}

theorem balanced (l : List (Fin L)) :
    ((l.map carry).sum + base (3*D)) (score L) = 0 := by
  have hh (i : Fin L) : carry i (score L) = 0 := by
    simp only [carry,Pi.add_apply,delta,score,min_eq_left i.isLt.le,
      min_eq_left (show i.val+1 ≤ L from i.isLt),pow_succ]
    ring
  induction l with
  | nil => simp [base,score]
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,add_assoc,Pi.add_apply,hh,ih,add_zero]

variable {V : Type} [Fintype V] [DecidableEq V]

/-- An exact representation of the coded sum has a large endpoint value. -/
theorem obstruction (hd : 0 < D)
    (u : V → Fin (3*D)) (g : V → Letter → Bool)
    {c : Coeff V} (hc : Bounded D c)
    {a : ℤ} (he : val c (fun i => g i (some L)) = a)
    (hr : ∀ y : Fin (3*D) → Letter,
      (stat y (score L) = 0 ↔ val c (fun i => g i (y (u i))) = 0)) :
    a ≠ 0 ∧ 2^(L-3*D) ∣ a.natAbs := by
  have hne : a ≠ 0 := by
    intro hn
    have hv := (hr (fun _ => some L)).mpr (by simp only [he,hn])
    simp only [stat,score,min_self,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hv
    exact mul_ne_zero (by positivity) (pow_ne_zero _ (by decide)) hv
  obtain ⟨p,hp,ep⟩ := word_poly u g hc
  have hz (l : List (Fin L)) (hl : l.length ≤ D) :
      p ((l.map carry).sum + base (3*D)) = 0 := by
    obtain ⟨y,hy⟩ := realize l hl
    rw [← hy,← ep]
    apply sum_eq_zero
    intro π _
    apply (hr (fun j => y (π j))).mp
    have eq : stat (fun j => y (π j)) = stat y :=
      funext fun f => Equiv.sum_comp π (fun j => f (y j))
    rw [eq,hy,balanced]
  have hh := forced hp hz
  rw [← ep] at hh
  refine ⟨hne, strip hne ?_⟩
  simpa only [he,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,
    nsmul_eq_mul] using hh

end Higher
