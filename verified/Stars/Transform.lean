import Stars.Graph
import Stars.Weights

/-! The factored local identity. The auxiliary scalar t with t² = -1/3
splits each edge weight between its two ends. Averaging a sign removes
all odd terms, exactly as in the even-subgraph expansion. -/
noncomputable section
namespace Stars.Host
open Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E]
def kernel (t : ℂ) (n : ℕ) (x y : Bool) : ℂ :=
  if n = 3 then 1 + t * (sgn x : ℂ) * (sgn y : ℂ) else 1

lemma choose_t : ∃ t : ℂ, t ^ 2 = -1/3 := by
  refine ⟨Complex.I * (Real.sqrt (1/3) : ℝ), ?_⟩
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  push_cast; ring

lemma Kvertex (t : ℂ) (ht : t^2 = -1/3) (s : Finset E) (h : s.card ≤ 3) (x : E → Bool) :
    (if good s x then (1:ℂ) else 0) =
      (if s.card = 3 then (3:ℂ)/4 else 1) *
        av (fun y => ∏ e ∈ s, kernel t s.card (x e) y) := by
  by_cases hc : s.card = 3
  · obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp hc
    rw [if_pos hc]
    simp only [hc,kernel,if_true,av_bool,prod_insert,prod_singleton,
      mem_insert,mem_singleton,ab,ac,bc,or_self,not_false_eq_true]
    unfold good
    simp only [filter_insert,filter_singleton,filter_empty]
    cases ha : x a <;> cases hb : x b <;> cases hd : x c <;>
      norm_num [ab,ac,bc,sgn] <;> ring_nf <;> rw [ht] <;> ring
  · have v : good s x := ⟨(card_filter_le _ _).trans (by omega), (card_filter_le _ _).trans (by omega)⟩
    simp [kernel,hc,v]

lemma Kedge (t : ℂ) (ht : t^2 = -1/3) (n m : ℕ) (y z : Bool) :
    av (fun x => kernel t n x y * kernel t m x z) =
    if n = 3 ∧ m = 3 then (wt y z : ℂ) else 1 := by
  by_cases hn : n = 3 <;> by_cases hm : m = 3 <;> cases y <;> cases z <;>
    norm_num [kernel,wt,av_bool,sgn,hn,hm] <;> ring_nf <;> rw [ht] <;> ring
end Stars.Host
