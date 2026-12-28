module
public import E.Bessel

@[expose] public section
noncomputable section
namespace Expo
open Finset Function
open scoped Classical

structure Mix where
  t : ℝ
  pos : 0 < t
  small : t ≤ 1

variable {F : Type} [CommRing F] [Fintype F] (M : Mix)
def Allowed (p : Dist F) := size F * M.t ≤ ∑ a, min (p.wt a) (p.wt (a+1))

theorem pair_mass {p : Dist F} (hp : Allowed M p) :
    ∃ a : F, M.t ≤ p.wt a ∧ M.t ≤ p.wt (a+1) := by
  have h : ∑ _ : F, M.t ≤ ∑ a, min (p.wt a) (p.wt (a+1)) := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact hp
  obtain ⟨a,_,ha⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨a,le_min_iff.mp ha⟩

def Mix.rho := 1 - M.t
theorem Mix.rho_nn : 0 ≤ M.rho := sub_nonneg.mpr M.small
theorem Mix.rho_lt : M.rho < 1 := sub_lt_self _ M.pos

def diff (p q : Dist F) : Dist F where
  wt x := avg q (fun y => p.wt (x+y))
  pos x := avg_nonneg _ fun _ => p.pos _
  total := by
    rw [← avg_sum q univ (fun y x => p.wt (x+y))]
    have h (y : F) : ∑ x, p.wt (x+y) = 1 :=
      (Equiv.sum_comp (Equiv.addRight y) p.wt).trans p.total
    simp only [h,avg_const]

theorem diff_allowed {p : Dist F} (hp : Allowed M p) (q : Dist F) : Allowed M (diff p q) := by
  let g (a : F) := min (p.wt a) (p.wt (a+1))
  calc
    _ = avg q (fun _ => size F * M.t) := (avg_const _ _).symm
    _ ≤ avg q (fun y => ∑ a, g (a+y)) := by
      apply avg_le
      intro y
      exact (hp).trans_eq (Equiv.sum_comp (Equiv.addRight y) g).symm
    _ ≤ _ := by
      rw [avg_sum]
      apply sum_le_sum
      intro a _
      apply le_min
      · exact avg_le q (fun _ => min_le_left _ _)
      apply avg_le q
      intro y
      rw [add_right_comm a 1 y]
      exact min_le_right _ _

def Mix.bound (e : ℝ) := ⌈1 / (M.t * (e/2)^2)⌉₊

variable {I Y : Type} [Fintype I] [Fintype Y] [DecidableEq I]
  (l : I → Dist F) (g : (I → F) → Y) {e : ℝ}

def regular (e : ℝ) := univ.filter fun i => energy l g i ≤ M.t * (e/2)^2

omit [CommRing F] in
theorem many_regular (he : 0 < e) :
    Fintype.card I ≤ (regular M l g e).card + M.bound e := by
  let T := M.t * (e/2)^2
  have ht : 0 < T := by have := M.pos; unfold T; positivity
  let s := univ.filter fun i => ¬energy l g i ≤ T
  have h : (s.card : ℝ) * T ≤ 1 := calc
    _ = ∑ _ ∈ s, T := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, energy l g i := sum_le_sum fun i hi =>
      (lt_of_not_ge (mem_filter.mp hi).2).le
    _ ≤ _ := (sum_le_univ_sum_of_nonneg (energy_nonneg l g)).trans (sum_energy l g)
  have h' : (s.card : ℝ) ≤ (M.bound e : ℝ) :=
    ((le_div_iff₀ ht).mpr h).trans (Nat.le_ceil _)
  have hc : (regular M l g e).card + s.card = Fintype.card I :=
    (card_filter_add_card_filter_not (s:=univ) (fun i => energy l g i ≤ T)).trans card_univ
  rw [← hc]
  exact Nat.add_le_add_left (by exact_mod_cast h') _

omit [CommRing F] in
theorem good_cond (he : 0 < e) {i : I} (hi : i ∈ regular M l g e)
    {a : F} (ha : M.t ≤ (l i).wt a) (y : Y) :
    |cond l (fun x => ind (g x = y)) i a - mass (joint l) g y| ≤ e/2 := by
  let f := fun x => ind (g x = y)
  have h : M.t * drift l f i a ^ 2 ≤ M.t * (e/2)^2 :=
    (mul_le_mul_of_nonneg_right ha (sq_nonneg _)).trans
      ((energy_lower l g i a y).trans (mem_filter.mp hi).2)
  have k := le_of_mul_le_mul_left h M.pos
  change |drift l f i a| ≤ e/2
  nlinarith [sq_abs (drift l f i a)]

theorem smooth [AddCommGroup Y] (hl : ∀ i, Allowed M (l i)) (he : 0 < e)
    {i : I} (hi : i ∈ regular M l g e)
    (s : Y) (hs : ∀ x a, g (update x i (a+1)) = g (update x i a) + s) (y : Y) :
    |mass (joint l) g (y+s) - mass (joint l) g y| ≤ e := by
  obtain ⟨a,ha,hb⟩ := pair_mass M (hl i)
  have h : cond l (fun x => ind (g x = y+s)) i (a+1) =
      cond l (fun x => ind (g x = y)) i a := by
    apply avg_eq
    intro x
    simp only [hs,add_left_inj]
  have u := abs_le.mp (good_cond M l g he hi hb (y+s))
  rw [h] at u
  have v := abs_le.mp (good_cond M l g he hi ha y)
  exact abs_le.mpr ⟨by linarith,by linarith⟩
