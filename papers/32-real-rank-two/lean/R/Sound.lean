module
public import R.Quadratic
@[expose] public section
noncomputable section
namespace Plane
open Finset

theorem isum_eq (f : ℕ → ℤ) (n : ℕ) :
    (isum f n : ℝ) = ∑ j ∈ range n, (f j : ℝ) := by
  induction n with
  | zero => simp [isum]
  | succ n ih =>
    change ((isum f n + f n : ℤ) : ℝ) = _
    rw [Int.cast_add,ih,sum_range_succ]

theorem batch_ok (A : ℕ → ℕ → ℤ) {n : ℕ} (h : batch A n = true) :
    ∀ i ∈ range n, ok A i = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    change (batch A n && ok A n) = true at h
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    intro i hi
    by_cases hi' : i = n
    · exact hi'.symm ▸ b
    · exact ih a i (mem_range.mpr (by rw [mem_range] at hi; omega))

theorem batch_nonneg (A : ℕ → ℕ → ℤ) (h : batch A 40 = true) (he : ∀ i j, A i j = A j i)
    (x : ℕ → ℝ) : 0 ≤ qform (range 40) (fun i j => A i j) x := by
  apply qdd _ _ (fun i j => by rw [he i j])
  intro i hi
  have r := batch_ok A h i hi
  rw [ok,decide_eq_true_eq] at r
  have u := (Int.cast_le (R:=ℝ)).mpr r
  rw [isum_eq] at u
  simpa using u

theorem cell_symm (near : Bool) (e u v : ℕ) (t : ℤ) :
    cell near e u v t = cell near e v u t := by
  by_cases h : u = v
  · rw [h]
  unfold cell
  simp only [Bool.or_comm (u == 0) (v == 0),h,Ne.symm h,ite_false,add_comm v u,
      add_comm (v-u) (u-v)]
  split <;> ring

theorem outer_pos (P : Cert) (x : ℕ → ℝ) :
    0 ≤ qform (range 40) (fun i j => outer P i j) x := by
  simp only [outer,Int.cast_add,Int.cast_mul,qadd]
  exact add_nonneg (add_nonneg (qsq _ (fun i => P.a i) _) (qsq _ (fun i => P.b i) _))
    (qsq _ (fun i => P.c i) _)

def endpoint (near : Bool) (e : ℕ) (t : ℤ) : K :=
  fun i j => cell near e i j t

theorem endpoint_pos {near : Bool} {e : ℕ} {P : Cert} {t : ℤ}
    (h : batch (residual near e P t) 40 = true) (x : ℕ → ℝ) :
    0 ≤ qform (range 40) (endpoint near e t) x := by
  have a := batch_nonneg _ h (by
    intro i j
    rw [residual,residual,cell_symm near e i j t,outer,outer]
    ring) x
  have eq : endpoint near e t = fun i j =>
      (residual near e P t i j:ℝ) + (outer P i j:ℝ) := by
    funext i j
    simp [endpoint,residual]
  rw [eq,qadd]
  exact add_nonneg a (outer_pos P x)

theorem has_cert (near : Bool) {e : ℕ} (he : e ≤ 1) :
    ∃ P, valid near e P = true := by
  cases near <;> interval_cases e
  · exact ⟨_,verifyFarEven⟩
  · exact ⟨_,verifyFarOdd⟩
  · exact ⟨_,verifyNearEven⟩
  · exact ⟨_,verifyNearOdd⟩

def blend (near : Bool) (e : ℕ) : K := fun i j =>
  ((lo:ℝ)+1-d*sharp)*endpoint near e lo i j +
    (d*sharp-(lo:ℝ))*endpoint near e (lo+1) i j

theorem blend_pos (near : Bool) {e : ℕ} (he : e ≤ 1) (x : ℕ → ℝ) :
    0 ≤ qform (range 40) (blend near e) x := by
  obtain ⟨P,h⟩ := has_cert near he
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  unfold blend
  rw [qadd,qscale,qscale]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr sharp_range.2) (endpoint_pos a x))
    (mul_nonneg (sub_nonneg.mpr sharp_range.1) (endpoint_pos b x))

end Plane
