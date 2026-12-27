module
public import M.Sums
@[expose] public section
noncomputable section
namespace Spectral
open Finset
set_option maxHeartbeats 1500000

variable {I : Type*} [Fintype I] {a q : I → ℝ}
def avg (q a : I → ℝ) := ∑ i, q i*a i

theorem avg_add (q f g : I → ℝ) :
    avg q (fun i => f i + g i) = avg q f + avg q g := by
  simp [avg,mul_add,sum_add_distrib]

theorem avg_sub (q f g : I → ℝ) :
    avg q (fun i => f i - g i) = avg q f - avg q g := by
  simp [avg,mul_sub,sum_sub_distrib]

theorem avg_mul (q : I → ℝ) (s : ℝ) (f : I → ℝ) :
    avg q (fun i => s*f i) = s*avg q f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem Simplex.avg_const (d : Simplex q) (s : ℝ) :
    avg q (fun _ => s) = s := by rw [avg,← sum_mul,d.total,one_mul]

theorem Simplex.avg_mono (d : Simplex q) {f g : I → ℝ} (e : ∀ i, f i ≤ g i) :
    avg q f ≤ avg q g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (e i) (d.pos i)

theorem Simplex.avg_pos (d : Simplex q) {f : I → ℝ} (e : ∀ i, 0 ≤ f i) : 0 ≤ avg q f :=
  sum_nonneg fun i _ => mul_nonneg (d.pos i) (e i)

theorem Simplex.tail_atom (d : Simplex a) (i : I) (hm : ∀ j, a j ≤ a i) (k : I) :
    (1-a i)*a k - a k^2 ≤ tail (a i) (t2 a) := by
  classical
  by_cases e : k = i
  · subst k
    rcases le_total (a i) (1/3) with h|h
    · have tl := (d.limits i hm).tm
      unfold tail
      nlinarith [d.pos i]
    · have hl := (d.limits i hm).mid h
      unfold low at hl
      linarith only [hl]
  have hk : k ∈ univ.erase i := by simp [e]
  have ht := sq_total (s:=(univ.erase i).erase k) d.pos
  simp only [sum_erase_eq_sub hk,sum_erase_eq_sub (mem_univ i),d.total] at ht
  unfold tail t2
  linarith only [ht]

theorem Simplex.moments (d : Simplex a) (i : I) (hm : ∀ j, a j ≤ a i)
    (e : Simplex q) :
    Moments (a i) (t2 a) (t3 a) (avg q a) (avg q (fun j => a j^2))
      (avg q (fun j => a j^3)) := by
  let x := avg q a
  have xp := e.avg_pos d.pos
  refine ⟨xp,(e.avg_mono (g:=fun _ => a i) hm).trans_eq (e.avg_const _),?_,?_,?_,?_,?_⟩
  · have k := e.avg_pos (f:=fun j => a j^2-2*x*a j+x^2)
      (fun j => by nlinarith only [sq_nonneg (a j-x)])
    rw [avg_add,avg_sub,avg_mul,e.avg_const] at k
    unfold x at k
    linarith only [k]
  · have k := e.avg_pos (f:=fun j => a j^3-2*x*a j^2+x^2*a j)
      (fun j => by linarith only [mul_nonneg (d.pos j) (sq_nonneg (a j-x))])
    rw [avg_add,avg_sub,avg_mul,avg_mul] at k
    unfold x at k
    linarith only [k]
  · have k := e.avg_mono (f:=fun j => (1-a i)*a j-a j^2) (g:=fun _ => tail (a i) (t2 a))
      (d.tail_atom i hm)
    rw [avg_sub,avg_mul,e.avg_const] at k
    linarith only [k]
  · have k := e.avg_pos (f:=fun j => b (t3 a)*a j-a j^2+a j^3)
      (fun j => by linarith only [mul_nonneg (d.pos j) (d.rem j)])
    rw [avg_add,avg_sub,avg_mul] at k
    exact k
  · intro h
    have l2 := e.avg_mono (f:=fun j => a j^2) (g:=a)
      (fun j => by nlinarith [d.le j,d.pos j])
    have l3 := e.avg_mono (f:=fun j => a j^3) (g:=fun j => a j^2)
      (fun j => by linarith only [mul_le_mul_of_nonneg_right (d.le j) (sq_nonneg (a j))])
    exact ⟨(l2.trans_eq h).antisymm (e.avg_pos (fun j => sq_nonneg _)),
      ((l3.trans l2).trans_eq h).antisymm (e.avg_pos (fun j => pow_nonneg (d.pos j) _))⟩
end Spectral
