module
public import E.High

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {m n : ℕ} {J : Type}

theorem two_checks (P : V F m → Prop) (G : V F m → F) (w : V F m)
    (p : ∀ x (a : F), P (x+a • w) ↔ P x) (g : ∀ x a, G (x+a • w) = G x + a * G w) (hw : G w ≠ 0) :
    av (fun x => ind (P x ∧ G x=0)) ≤ (1/size F) * av (fun x => ind (P x)) := by
  let H := fun x => ind (P x ∧ G x=0)
  have h (a : F) : av H = av (fun x => H (x+a • w)) :=
    av_via (Equiv.addRight (a • w)) H
  rw [← av_const (X:=F) (av H), av_eq h, av_swap,← av_mul]
  apply av_le
  intro x
  simp only [H,p,ind_and,av_mul]
  rw [mul_comm (1/size F)]
  apply mul_le_mul_of_nonneg_left _ (ind_nonneg _)
  apply av_hit
  intro u v hu hv
  rw [g] at hu hv
  exact mul_right_cancel₀ hw (add_left_cancel (hu.trans hv.symm))

theorem coupled (P : V F m → Prop) {B : Form F m} (b : Polar B)
    (w : V F m) (p : ∀ x (a : F), P (x+a • w) ↔ P x) (hw : B w w ≠ 0)
    (h : av (fun x => ind (P x)) ≤ 1/size F) :
    av (fun x => av (fun y => ind (P x ∧ P y ∧ B x y = 0))) ≤
      (2/size F)*(1/size F)*(1/size F) := by
  have hp := size_pos F
  have r (x : V F m) :
      av (fun y => ind (P x ∧ P y ∧ B x y = 0)) ≤
      ind (P x) * (1/size F*(1/size F)) + ind (P x ∧ B w x = 0)*(1/size F) := by
    simp only [ind_and,av_mul]
    rw [mul_assoc,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (ind_nonneg _)
    by_cases e : B w x = 0
    · rw [yes e,one_mul]
      apply le_add_of_nonneg_of_le (by positivity)
      apply le_trans _ h
      exact av_le fun y => by rw [← ind_and]; exact ind_mono And.left
    rw [no e,zero_mul,_root_.add_zero]
    simp only [← ind_and]
    rw [b.sym w x] at e
    exact (two_checks P (B x) w p (fun y => b.lin x y w) e).trans (mul_le_mul_of_nonneg_left h (by positivity))
  apply (av_le r).trans
  rw [av_add,av_rmul,av_rmul]
  have a := (two_checks P (B w) w p (fun y => b.lin w y w) hw).trans
    (mul_le_mul_of_nonneg_left h (by positivity))
  rw [show 2 / size F = 2 * (1 / size F) by ring]
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1/size F*(1/size F)),
    mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ 1/size F)]

omit [Fintype F] in
theorem pair_probe (v : Fin m → J → F) (i j : Fin m) (hi : v i ≠ 0) (hj : v j ≠ 0) :
    ∃ L : V F m → F, (∀ x a y, L (x + a • y) = L x + a * L y) ∧
      (∀ x, mix v x = 0 → L x = 0) ∧ L (unitV F i) ≠ 0 ∧ L (unitV F j) ≠ 0 := by
  have a (x : V F m) (s : F) (y : V F m) (k : J) :
      mix v (x+s • y) k = mix v x k+s*mix v y k := by
    simp only [mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,sum_add_distrib,mul_sum]
  have b (t : Fin m) (k : J) : mix v (unitV F t) k = v t k := by
    simp [mix,unitV,Pi.single_apply,ite_mul]
  obtain ⟨r,u⟩ := Function.ne_iff.mp hi
  obtain ⟨t,w⟩ := Function.ne_iff.mp hj
  change v i r ≠ 0 at u
  change v j t ≠ 0 at w
  by_cases c : v j r = 0
  · by_cases d : v i t = 0
    · refine ⟨fun x => mix v x r + mix v x t,?_,?_,?_,?_⟩
      · intro x s y; simp only [a];ring
      · intro x z; simp [z]
      · simp only [b,d,_root_.add_zero];exact u
      simp only [b,c,zero_add];exact w
    exact ⟨fun x => mix v x t,fun x s y => a x s y t,
      fun x z => congrFun z t,by simpa only [b] using d,by simpa only [b] using w⟩
  exact ⟨fun x => mix v x r,fun x s y => a x s y r,
    fun x z => congrFun z r,by simpa only [b] using u,by simpa only [b] using c⟩

theorem mixed_two (odd : (2:F) ≠ 0) (v : Fin m → J → F) (i j : Fin m)
    (hi : v i ≠ 0) (hj : v j ≠ 0) {B : Form F m} (b : Polar B) (hd : Hollow B)
    (bij : B (unitV F i) (unitV F j) ≠ 0) :
    av (fun x => av (fun y => ind (mix v x=0 ∧ mix v y=0 ∧ B x y = 0))) ≤
      (2/size F)*(1/size F)*(1/size F) := by
  obtain ⟨L,h,g,p,q⟩ := pair_probe v i j hi hj
  let u := unitV F i
  let t := unitV F j
  let w := (L t) • u + (-L u) • t
  have k : L w = 0 := by
    have a : L 0 = 0 := by simpa using h 0 1 0
    have r : L (L t • u) = L t * L u := by simpa only [a,zero_add] using h 0 (L t) u
    unfold w
    rw [h,r];ring
  have a : B w w ≠ 0 := by
    have f : B w w = - (2 * L t * L u * B u t) := by
      unfold w
      rw [b.left,b.lin,b.lin,b.smul,b.sym _ u,b.smul,b.smul,b.sym _ t,b.smul]
      simp only [u,t,hd i,hd j,b.sym (unitV F j) (unitV F i)]
      ring
    rw [f]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero odd q) p) bij)
  have c : av (fun x => ind (L x=0)) ≤ 1/size F := by
    apply line_bound i
    intro x s r hs hr
    have e (z : F) : Pi.single i z = z • u := by
      funext l
      simp [u,unitV,Pi.single_apply]
    rw [e,h] at hs hr
    exact mul_right_cancel₀ p (add_left_cancel (hs.trans hr.symm))
  apply le_trans _ (coupled (fun x => L x=0) b w (fun x a => by rw [h,k,mul_zero,_root_.add_zero]) a c)
  exact av_le fun x => av_le fun y => ind_mono fun r => ⟨g _ r.1,g _ r.2.1,r.2.2⟩
