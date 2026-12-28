module
public import E.TwoRows
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv
open scoped Classical
variable {F : Type} [Field F] {n m : ℕ}

def Live (W : Arr F n m) := ∀ i, ∃ j, W j i ≠ 0

theorem relation_expand (a : V F (n+2)) (W : Arr F n m) (x y : V F m) (j : Fin m) :
    combination a (prepend y (prepend x W)) j =
    a 0*y j + (a (Fin.succ 0)*x j + ∑ k : Fin n, a k.succ.succ*W j k) := by
  unfold combination
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [prepend,add_zero,add_succ]

def solve (a : V F (n+2)) (z : V F m) (W : Arr F n m) (j : Fin m) : F :=
  (z j - ∑ k : Fin n, a k.succ.succ * W j k) / a 0

theorem relation_first {a : V F (n+2)} (h : a 0 ≠ 0) {z : V F m} {W : Arr F n m}
    {x y : V F m} (g : combination a (prepend y (prepend x W)) = z) :
    y = solve a z W + (-a (Fin.succ 0) / a 0) • x := by
  funext i
  have l := congrFun g i
  rw [relation_expand] at l
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,solve]
  field_simp
  linear_combination l

variable [Fintype F]
theorem av_pin {X : Type} [Fintype X] [Nonempty X] (p b : X → Prop) (w : X)
    (h : ∀ x, p x → x=w ∧ b x) :
    av (fun x => ind (p x)) ≤ (1/size X)*ind (b w) := by
  rw [← av_one w,← av_rmul]
  apply av_le
  intro i
  rw [← ind_and]
  exact ind_mono fun m => ⟨(h _ m).1,(h _ m).1 ▸ (h _ m).2⟩

def relMass (a : V F (n+2)) (z : V F (n+1)) :=
  av (fun W : Arr F (n+2) (n+1) => ind (Bad W ∧ Live W ∧ combination a W=z))

theorem rel_double {a : V F (n+2)} (odd : (2:F) ≠ 0)
    (h : a 0 ≠ 0) (g : a (Fin.succ 0) ≠ 0) (z : V F (n+1)) :
    relMass a z ≤ (1/size (V F (n+1)))*Real.sqrt (squareCost F n) := by
  let c := -a (Fin.succ 0)/a 0
  have k := two_rows_sq odd (show c ≠ 0 from div_ne_zero (neg_ne_zero.mpr g) h)
    (fun C => solve a z (tr C))
  rw [relMass,av_prepend,av_prepend]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le k)
    (one_div_nonneg.mpr (size_pos _).le))
  rw [av_tr (fun W : Arr F n (n+1) =>
    av (fun x => ind (Bad (prepend (solve a z W + c • x) (prepend x W))))),← av_mul]
  apply av_le
  intro W
  rw [← av_mul]
  apply av_le
  intro x
  exact av_pin _ (fun y => Bad (prepend y (prepend x W))) _ fun _ r =>
    ⟨relation_first h r.2.2,r.1⟩

theorem rel_single {a : V F (n+2)} (h : a 0 ≠ 0)
    (g : ∀ i, i ≠ 0 → a i = 0) (z : V F (n+1)) :
    relMass a z ≤ (1/size (V F (n+1))) * beta F (n+1) n := by
  let v : V F (n+1) := fun j => z j / a 0
  have e (W : Arr F (n+1) (n+1)) (x : V F (n+1))
      (p : combination a (prepend x W) = z) : x=v := by
    funext j
    have b := congrFun p j
    rw [combination,Fin.sum_univ_succ] at b
    simp only [g _ (Fin.succ_ne_zero _),zero_mul,sum_const_zero,_root_.add_zero,prepend,add_zero] at b
    exact (eq_div_iff h).mpr ((mul_comm _ _).trans b)
  rw [relMass,av_prepend]
  by_cases b : v = 0
  · apply av_bound
    intro W
    apply av_bound
    intro x
    rw [no (by
      rintro ⟨_,l,r⟩
      obtain ⟨j,hj⟩ := l 0
      exact hj (by rw [e W x r,b];rfl) : ¬(Bad (prepend x W) ∧ Live (prepend x W) ∧
        combination a (prepend x W)=z))]
    exact mul_nonneg (one_div_nonneg.mpr (size_pos _).le) (beta_nonneg _ _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (fixed_row v b) (one_div_nonneg.mpr (size_pos _).le))
  rw [← av_mul]
  exact av_le fun W => av_pin _ (fun x => Bad (prepend x W)) v fun x r =>
    ⟨e W x r.2.2,r.1⟩

theorem rel_perm (a : V F (n+2)) (z : V F (n+1)) (s : Perm (Fin (n+2))) :
    relMass a z = relMass (fun i => a (s i)) z := by
  let e : Perm (Arr F (n+2) (n+1)) :=
    Equiv.piCongrRight (fun _ => s.symm.arrowCongr (Equiv.refl F))
  unfold relMass
  conv => rhs; rw [av_via e]
  apply av_eq
  intro W
  have b : Bad (e W) ↔ Bad W := by
    constructor
    · intro h r hr
      have t := h _ (s.symm.injective.comp hr)
      change pm (fun j i => W j (s (s.symm (r i)))) = 0 at t
      simpa only [apply_symm_apply,minor] using t
    exact fun h r hr => h _ (s.injective.comp hr)
  have l : Live (e W) ↔ Live W := by
    constructor
    · intro p i
      obtain ⟨j,u⟩ := p (s.symm i)
      change W j (s (s.symm i)) ≠ 0 at u
      exact ⟨j,by simpa only [apply_symm_apply] using u⟩
    exact fun p i => p (s i)
  have c : combination (fun i => a (s i)) (e W) = combination a W :=
    funext fun j => Equiv.sum_comp s (fun i => a i * W j i)
  rw [b,l,c]

theorem rel_bound (odd : (2:F) ≠ 0) (a : V F (n+2)) (ha : a ≠ 0) (z : V F (n+1)) :
    relMass a z ≤ (1/size (V F (n+1))) *
      (beta F (n+1) n + Real.sqrt (squareCost F n)) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  have k := one_div_nonneg.mpr (size_pos (V F (n+1))).le
  by_cases b : ∀ j, j ≠ i → a j = 0
  · rw [rel_perm a z (swap 0 i)]
    apply (rel_single _ _ z).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.sqrt_nonneg _)) k)
    · simpa using hi
    intro j hj
    apply b
    simpa using (swap 0 i).injective.ne hj
  push Not at b
  obtain ⟨j,hj,g⟩ := b
  obtain ⟨s,h₀,h₁⟩ := ex_perm_pair i j hj.symm
  rw [rel_perm a z s]
  exact (rel_double odd (by simpa only [h₀,Pi.zero_apply] using hi : a (s 0) ≠ 0)
    (by rwa [h₁]) z).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (beta_nonneg _ _ _)) k)
