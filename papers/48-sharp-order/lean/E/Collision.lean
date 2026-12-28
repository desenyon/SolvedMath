module
public import E.Mean

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv
open scoped Classical

variable {X Y I : Type} [Fintype X] [Fintype I]

theorem av_times (f g : X → ℝ) :
    av f * av g = av (fun i => av (fun j => f i * g j)) := by
  simp only [av_mul,av_rmul]

def pairs (v : I → Y) (G : Y → Prop) :=
  av (fun i => av (fun j => ind (v i = v j ∧ G (v i))))

theorem pair_estimate [Nonempty X] [Nonempty I] (v : I → Y) (G : Y → Prop) (f : X → Y) (p t : ℝ)
    (h : ∀ i, av (fun x => ind (f x = v i)) = p) :
    2*t*av (fun i => ind (G (v i))) * p ≤ t^2 * p + pairs v G := by
  let H (x : X) (i : I) := ind (f x = v i ∧ G (v i))
  let g (x : X) := av (H x)
  have mean : av g = p * av (fun i => ind (G (v i))) := by
    unfold g
    rw [av_swap,← av_mul]
    apply av_eq
    intro i
    simp only [H,ind_and,av_rmul,h]
  have second : av (fun x => g x * g x) = p * pairs v G := by
    simp only [g,av_times,pairs]
    rw [av_swap,← av_mul]
    apply av_eq
    intro i
    rw [av_swap,← av_mul]
    apply av_eq
    intro j
    have eq (x : X) : H x i * H x j = ind (f x = v i) * ind (v i = v j ∧ G (v i)) := by
      unfold H
      by_cases b : f x = v i
      · by_cases c : v i = v j <;> simp [ind,b,c]
      simp [ind,b]
    simp only [eq,av_rmul,h]
  by_cases hp : 0 < p
  · have a : 2*(t*p)*av g ≤ (t*p)^2+av (fun x => g x * g x) := by
      rw [← av_mul,← av_const (X:=X) ((t*p)^2),← av_add]
      exact av_le fun x => by nlinarith [sq_nonneg (g x-t*p)]
    rw [mean,second] at a
    apply le_of_mul_le_mul_left _ hp
    linarith
  obtain ⟨i⟩ := ‹Nonempty I›
  have ht : 0 ≤ p := (h i) ▸ av_nonneg fun _ => ind_nonneg _
  rw [le_antisymm (not_lt.mp hp) ht]
  simp only [mul_zero,zero_add]
  exact av_nonneg fun _ => av_nonneg fun _ => ind_nonneg _

variable {F : Type} [Field F] [Fintype F] {m : ℕ} {J : Type}

def mix (v : Fin m → J → F) (x : V F m) : J → F := fun j => ∑ i, x i * v i j
def chance (v : Fin m → J → F) := av (fun x => ind (mix v x = 0))
def emptySpan (v : Fin m → J → F) := ∀ i, v i = 0
def zeros (v : Fin m → J → F) := av (fun i => ind (v i = 0))

theorem chance_nonneg (v : Fin m → J → F) : 0 ≤ chance v :=
  av_nonneg fun _ => ind_nonneg _

omit [Fintype F] in
theorem mix_shift (v : Fin m → J → F) (i : Fin m) (a : F) (x : V F m) (j : J) :
    mix v (x + Pi.single i a) j = mix v x j + a * v i j := by
  simp [mix,add_mul,sum_add_distrib,Pi.single_apply,ite_mul]

theorem chance_eq (v : Fin m → J → F) (i : Fin m) :
    av (fun x => ind (mix v x = v i)) = chance v := by
  rw [av_via (Equiv.addRight (Pi.single i (1:F) : V F m))]
  apply av_eq
  intro x
  congr 1
  simp [Equiv.addRight,funext_iff,mix_shift]

theorem av_hit (f : F → Prop) (h : ∀ x y, f x → f y → x=y) :
    av (fun a => ind (f a)) ≤ 1 / size F := by
  rw [av_count]
  apply div_le_div_of_nonneg_right _ (size_pos _).le
  exact_mod_cast (card_le_one (s:=univ.filter f)).mpr (fun a ha b hb => h _ _ (mem_filter.mp ha).2 (mem_filter.mp hb).2)

theorem line_bound (i : Fin m) (P : V F m → Prop)
    (h : ∀ (x : V F m) (a b : F), P (x + Pi.single i a) → P (x + Pi.single i b) → a = b) :
    av (fun x => ind (P x)) ≤ 1 / size F := by
  have a (b : F) : av (fun x => ind (P x)) = av (fun x : V F m => ind (P (x + Pi.single i b))) :=
    av_via (Equiv.addRight (Pi.single i b : V F m)) (fun x => ind (P x))
  rw [← av_const (X:=F) (av (fun x => ind (P x))), av_eq a, av_swap]
  refine av_bound (X:=V F m) ?_
  intro x
  exact av_hit (fun b : F => P (x + Pi.single i b)) (h x)

theorem chance_le (v : Fin m → J → F) (h : ¬emptySpan v) : chance v ≤ 1 / size F := by
  obtain ⟨i,hi⟩ := not_forall.mp h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  change v i j ≠ 0 at hj
  refine line_bound i (fun x => mix v x = 0) ?_
  intro x b c u w
  have l : mix v (x + Pi.single i b) j = mix v (x + Pi.single i c) j :=
    congrFun (u.trans w.symm) j
  rw [mix_shift,mix_shift] at l
  exact mul_right_cancel₀ hj (add_left_cancel l)

theorem collision (v : Fin (m+1) → J → F) : chance v ≤ pairs v (fun _ => True) := by
  have u := pair_estimate v (fun _ => True) (mix v) (chance v) 1 (chance_eq v)
  simp only [yes trivial,av_const] at u
  linarith

theorem refined (v : Fin (m+1) → J → F) {t : ℝ} (ht : 0 < t) :
    (1-t)*chance v ≤ (1/size F)*zeros v + ind (emptySpan v) +
      (1/t)*pairs v (· ≠ 0) := by
  have z : 0 ≤ zeros v := av_nonneg fun _ => ind_nonneg _
  have p := chance_nonneg v
  have d : 0 ≤ pairs v (· ≠ 0) := av_nonneg fun _ => av_nonneg fun _ => ind_nonneg _
  have a : chance v * zeros v ≤ (1/size F)*zeros v + ind (emptySpan v) := by
    by_cases h : emptySpan v
    · have l : chance v ≤ 1 := av_bound fun _ => ind_le_one _
      have l' : zeros v ≤ 1 := av_bound fun _ => ind_le_one _
      rw [yes h]
      exact ((mul_le_mul_of_nonneg_right l z).trans (by rw [one_mul]; exact l')).trans (le_add_of_nonneg_left
        (mul_nonneg (one_div_nonneg.mpr (size_pos F).le) z))
    rw [no h,_root_.add_zero]
    exact mul_le_mul_of_nonneg_right (chance_le _ h) z
  have b : av (fun i => ind (v i ≠ 0)) = 1 - zeros v := by
    unfold zeros
    rw [← av_const (X:=Fin (m+1)) 1,← av_sub]
    exact av_eq fun i => by by_cases g : v i = 0 <;> simp [ind,g]
  have u := pair_estimate v (· ≠ 0) (mix v) (chance v) t (chance_eq v)
  rw [b] at u
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add t,← mul_assoc t (1/t),mul_one_div_cancel ht.ne',one_mul]
  linarith [mul_le_mul_of_nonneg_left a ht.le,mul_nonneg (sq_nonneg t) p]
