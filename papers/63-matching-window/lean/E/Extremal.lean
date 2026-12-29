module
public import E.Step

@[expose] public section
noncomputable section
namespace Expo
open Finset Function Real
open scoped Classical

variable {X : Type} [Fintype X] [Nontrivial X] {t : ℝ} {m n : ℕ}

def CeilLaw (t : ℝ) (p : Dist X) := ∀ a, p.wt a ≤ 1-t

theorem single_extreme (p : Dist X) (h : CeilLaw t p) (g : X → ℝ) :
    ∃ a b : X, b ≠ a ∧ avg p g ≤ (1-t)*g a+t*g b := by
  obtain ⟨a,_,z⟩ := exists_max_image univ g univ_nonempty
  obtain ⟨y,yne⟩ := exists_ne a
  obtain ⟨b,hb,d⟩ := exists_max_image (univ.erase a) g
    ⟨y,mem_erase.mpr ⟨yne,mem_univ _⟩⟩
  refine ⟨a,b,(mem_erase.mp hb).1,?_⟩
  have q : (∑ i ∈ univ.erase a, p.wt i) = 1-p.wt a := by
    rw [← p.total,sum_erase_eq_sub (mem_univ a)]
  have e := sum_le_sum (s:=univ.erase a) fun i hi =>
    mul_le_mul_of_nonneg_left (d i hi) (p.pos i)
  rw [← sum_mul,q] at e
  rw [avg,← add_sum_erase _ _ (mem_univ a)]
  linarith only [e,mul_nonneg (sub_nonneg.mpr (h a)) (sub_nonneg.mpr (z b (mem_univ _)))]

theorem bounded_average (p : Dist X) (h : CeilLaw t p) (a : 0 ≤ t) (b : t ≤ 1/2)
    (g : X → ℝ) {u : ℝ} (m : ∀ x, g x ≤ 1-u) (d : ∑ x, g x = 1)
    (z : ∀ x, 0 ≤ g x) :
    avg p g ≤ (1-t)*(1-u)+t*u := by
  obtain ⟨x,y,ne,e⟩ := single_extreme p h g
  have f : g x + g y ≤ 1 := by
    have w := sum_le_sum_of_subset_of_nonneg (subset_univ ({x,y} : Finset X)) (f:=g)
      (fun i _ _ => z i)
    rwa [sum_pair ne.symm,d] at w
  linarith only [e,mul_le_mul_of_nonneg_left f a,
    mul_le_mul_of_nonneg_left (m x) (by linarith : 0 ≤ 1-2*t)]

def twoLaw (t : ℝ) (h : 0 ≤ t) (u : t ≤ 1) (x y : X) : Dist X where
  wt a := (1-t)*ind (a=x) + t*ind (a=y)
  pos _ := add_nonneg (mul_nonneg (sub_nonneg.mpr u) (ind_nonneg _)) (mul_nonneg h (ind_nonneg _))
  total := by simp [ind,sum_add_distrib]

omit [Nontrivial X] in
theorem two_avg (a : 0 ≤ t) (b : t ≤ 1) (x y : X) (g : X → ℝ) :
    avg (twoLaw t a b x y) g = (1-t)*g x+t*g y := by
  simp [avg,twoLaw,ind,add_mul,sum_add_distrib]

theorem column_extreme (t : Fin n → ℝ) (a : ∀ i, 0 ≤ t i) (u : ∀ i, t i ≤ 1)
    (p : Fin n → Dist X) (h : ∀ i, CeilLaw (t i) (p i)) (f : V X n → ℝ) :
    ∃ x y : Fin n → X, (∀ i, y i ≠ x i) ∧ avg (joint p) f ≤
      avg (joint (fun i => twoLaw (t i) (a i) (u i) (x i) (y i))) f := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0,Fin.elim0,(fun i => Fin.elim0 i),?_⟩
    exact le_of_eq (congrArg (fun r => avg (joint r) f) (funext fun i => Fin.elim0 i))
  | succ n ih =>
    let r := fun i : Fin n => p i.succ
    let g := fun x => avg (joint r) (fun z => f (add x z))
    obtain ⟨x,y,ne,e⟩ := single_extreme (p 0) (h 0) g
    rw [← two_avg (a 0) (u 0)] at e
    let b := twoLaw (t 0) (a 0) (u 0) x y
    let G := fun z => avg b (fun s => f (add s z))
    obtain ⟨v,w,d,q⟩ := ih (fun i => t i.succ) (fun i => a i.succ) (fun i => u i.succ)
      r (fun i => h i.succ) G
    refine ⟨add x v,add y w,?_,?_⟩
    · intro i
      cases i using Fin.cases
      · exact ne
      rw [add_succ,add_succ]
      exact d _
    rw [split_avg,avg_comm,split_avg]
    apply le_trans e
    unfold g
    rw [avg_comm]
    simpa only [G,b,add_succ,add_zero] using q
