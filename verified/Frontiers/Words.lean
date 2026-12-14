import Frontiers.Hypercube
import Mathlib.Data.Sym.Card
/-! Count words by their first letter and prescribed histogram. -/
noncomputable section
namespace Cube
open Finset Nat
variable {C : Type} [Fintype C] [DecidableEq C]

def words (a : C → ℕ) (d : ℕ) := univ.filter (fun x : Fin d → C => hist x = a)
def down (a : C → ℕ) (c j : C) := a j - if c=j then 1 else 0
def fac (a : C → ℕ) := ∏ c, (a c)!

lemma consume (a : C → ℕ) (c : C) (h : 0 < a c) :
    bump c (down a c) = a ∧ fac a = a c * fac (down a c) := by
  constructor
  · funext j;by_cases e : c=j
    · subst j;simp [bump,down];omega
    simp [bump,down,e]
  unfold fac
  rw [← mul_prod_erase _ _ (mem_univ c),← mul_prod_erase univ (fun j => (down a c j)!) (mem_univ c)]
  have e : (a c)! = a c * (down a c c)! := by
    simp only [down,if_true]
    simpa [Nat.sub_add_cancel h] using factorial_succ (a c-1)
  rw [e,mul_assoc]
  congr 2
  exact prod_congr rfl fun j hj => by simp [down,Ne.symm (mem_erase.mp hj).1]

omit [Fintype C] in
lemma hist_cons {d : ℕ} (c : C) (x : Fin d → C) :
    hist ((Fin.consEquiv (n:=d) (fun _ => C)) (c,x)) = bump c (hist x) := by
  funext a;unfold hist bump;rw [Fin.sum_univ_succ];simp [Fin.consEquiv]

lemma factorial_words (d : ℕ) (a : C → ℕ) (ha : ∑ c, a c = d) :
    d ! ≤ (words a d).card * fac a := by
  induction d generalizing a with
  | zero =>
    have e : a = 0 := by
      funext c;exact Nat.eq_zero_of_le_zero ((single_le_sum (f:=a)
        (by intros;omega) (mem_univ c)).trans ha.le)
    have h (x : Fin 0 → C) : hist x = 0 := by funext i;simp [hist]
    simp [words,e,h,fac]
  | succ d ih =>
    let t (c : C) := (univ : Finset (Fin d → C)).filter fun x => bump c (hist x) = a
    have u : (words a (d+1)).card = ∑ c, (t c).card := by
      let e := Fin.consEquiv (n:=d) (fun _ => C)
      simp only [words,t,card_filter]
      rw [← e.sum_comp (fun x => if hist x = a then 1 else (0:ℕ)),Fintype.sum_prod_type]
      simp only [e,hist_cons]
    rw [u,sum_mul,factorial_succ,← ha,sum_mul]
    apply sum_le_sum;intro c _
    by_cases p : 0 < a c
    · obtain ⟨l,r⟩ := consume a c p
      have g : ∑ j, down a c j = d := by
        rw [← l] at ha
        simp [bump,sum_add_distrib] at ha;omega
      have b : words (down a c) d ⊆ t c := by
        intro x hx
        exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp hx).2,l]⟩
      have f := Nat.mul_le_mul_left (a c) ((ih _ g).trans (Nat.mul_le_mul_right _ (card_le_card b)))
      rw [r];exact f.trans_eq (by ring)
    simp [Nat.eq_zero_of_not_pos p]
end Cube
