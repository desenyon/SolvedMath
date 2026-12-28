module
public import E.Shared

@[expose] public section
noncomputable section
namespace Expo
open Finset Equiv
open scoped Classical

theorem av_sq_le {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) :
    (av f)^2 ≤ av (fun x => f x * f x) := by
  have g : 2 * av f * av f ≤ av (fun x => f x*f x) + (av f)^2 := by
    rw [← av_mul (2 * av f),← av_const (X:=X) ((av f)^2),← av_add]
    exact av_le fun x => by nlinarith [sq_nonneg (f x - av f)]
  linarith

theorem av_collision {I Y Z : Type} [Fintype I] [Nonempty I] [Fintype Y] [Nonempty Y]
    (f : I → Y) (P : I → Prop) (v : I → Z)
    (h : ∀ i j, P i → P j → f i = f j → v i = v j) :
    (av (fun i => ind (P i)))^2 ≤ size Y * av (fun i => av (fun j => ind (v i = v j))) := by
  let H := fun (y : Y) i => ind (P i ∧ y = f i)
  let g := fun y => av (H y)
  have m : av g = av (fun i => ind (P i)) * (1/size Y) := by
    unfold g
    rw [av_swap]
    simp only [H,ind_and,av_mul,av_one,av_rmul]
  have b : av (fun y => g y * g y) ≤
      1/size Y * av (fun i => av (fun j => ind (v i = v j))) := by
    simp only [g,av_times]
    rw [av_swap,← av_mul]
    apply av_le
    intro i
    rw [av_swap,← av_mul]
    apply av_le
    intro j
    rw [← av_one (f i),← av_rmul]
    apply av_le
    intro y
    unfold H
    rw [← ind_and,← ind_and]
    exact ind_mono fun ⟨⟨pi,yi⟩,pj,yj⟩ => ⟨yi,h i j pi pj (yi.symm.trans yj)⟩
  have a := (av_sq_le g).trans b
  rw [m] at a
  have hp := size_pos Y
  field_simp at a
  linarith

variable {F : Type} [Field F] {n : ℕ}

def sliceHits (T : Cube F n) :=
  av (fun i : Fin n => av (fun j : Fin n => ind (T (unitV F i) = T (unitV F j))))

def mass (r : V F n → F) := av (fun i : Fin n => ind (r (unitV F i) ≠ 0))

variable [Fintype F] [NeZero n]
def Spread (T : Cube F n) (δ : ℝ) := size F ^ 3 * sliceHits T < δ^2

theorem Spread.rich {T : Cube F n} {δ : ℝ} (g : Spread T δ) (s : 0<δ) (u : δ<1) :
    Rich T := by
  intro x i j
  by_contra! e
  have a := av_collision (fun r => Tag T x i j (unitV F r)) (fun _ => True)
    (fun r => T (unitV F r)) (fun r t _ _ => e r t)
  have q : size (F × F × F) = size F ^ 3 := by
    simp only [size,Fintype.card_prod,Nat.cast_mul]
    ring
  rw [q] at a
  simp only [yes trivial,av_const] at a
  unfold Spread sliceHits at g
  nlinarith

theorem Spread.quiet {T : Cube F n} {δ : ℝ} (g : Spread T δ) (s : 0<δ)
    (h : Cubic T) {x i j : V F n} (p : Shared T x i j) (hj : ∀ t, T t j j = 0) :
    av (fun r : Fin n => ind (Quiet T x j (unitV F r))) < δ := by
  have a := av_collision (fun r => Tag T x i j (unitV F r))
    (fun r => Quiet T x j (unitV F r)) (fun r => T (unitV F r))
    (fun _ _ => h.quiet_equal p hj)
  have q : size (F × F × F) = size F ^ 3 := by
    simp only [size,Fintype.card_prod,Nat.cast_mul]
    ring
  rw [q] at a
  exact lt_of_not_ge fun k => (not_le_of_gt (a.trans_lt g)) (sq_le_sq' (by linarith) k)

theorem Spread.light {T : Cube F n} {δ : ℝ} (g : Spread T δ) (s : 0<δ)
    (h : Cubic T) {x i j : V F n} (p : Shared T x i j) (hj : ∀ t, T t j j = 0) :
    mass (T x i) < δ :=
  lt_of_le_of_lt (av_le fun r => ind_mono (p.2.2.2.2 r)) (g.quiet s h p hj)

def Heavy (B : Form F n) (δ : ℝ) := ∃ i : Fin n, δ ≤ mass (B (unitV F i))

def Witness (B : Form F n) (δ : ℝ) (i : Fin n) :=
  mass (B (unitV F i)) < δ ∧ ∃ j, B (unitV F i) (unitV F j) ≠ 0

omit [Fintype F] [NeZero n] in
theorem witness_forces (odd : (2:F) ≠ 0) {B : Form F n} (h : Polar B) (d : Hollow B)
    (l : Low B) {δ : ℝ} (b : Heavy B δ) {i r : Fin n}
    (p : Witness B δ i) (q : Witness B δ r) {x : V F n} (a : B (unitV F r) x = 0) :
    B (unitV F i) x = 0 := by
  obtain ⟨j,hj⟩ := b
  have link (t : Fin n) (ht : Witness B δ t) : B (unitV F t) (unitV F j) ≠ 0 := by
    intro e
    obtain ⟨hs,k,hk⟩ := ht
    apply (not_le_of_gt hs)
    apply hj.trans
    apply av_le
    intro v
    apply ind_mono
    intro hv hu
    have c := l t k hk (unitV F j) (unitV F v)
    rw [e,hu,zero_mul,zero_mul,zero_add] at c
    exact mul_ne_zero hk hv c
  have g := l i j (link i p)
  have eq := g (unitV F r) (unitV F r)
  rw [d r,mul_zero,h.sym (unitV F j) (unitV F r)] at eq
  have z : B (unitV F i) (unitV F r) = 0 := by
    apply (mul_eq_zero.mp (show (2*B (unitV F r) (unitV F j))*B (unitV F i) (unitV F r) = 0
      from ?_)).resolve_left (mul_ne_zero odd (link r q))
    linear_combination -eq
  have e := g (unitV F r) x
  rw [a,z,zero_mul,zero_add,mul_zero,h.sym (unitV F j) (unitV F r)] at e
  exact (mul_eq_zero.mp e.symm).resolve_right (link r q)

omit [Fintype F] [NeZero n] in
theorem notHeavy {δ : ℝ} (s : 0<δ) (b : Form F n) {j : Fin n} :
    mass (b (unitV F j)) ≤ δ + ind (Heavy b δ) := by
  by_cases k : Heavy b δ
  · rw [yes k]
    have z : mass (b (unitV F j)) ≤ 1 := by
      cases n with
      | zero => exact Fin.elim0 j
      | succ => exact av_bound fun _ => ind_le_one _
    linarith
  rw [no k,_root_.add_zero]
  exact (lt_of_not_ge fun h => k ⟨j,h⟩).le
