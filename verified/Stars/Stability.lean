import Stars.Charge
noncomputable section
namespace Stars
open Finset

def decay : ℝ := 997/1000
lemma decay_pos : 0 < decay := by norm_num [decay]
lemma decay_lt : decay < 1 := by norm_num [decay]

variable {V E : Type} [Fintype V] [DecidableEq V]
lemma moment_exact (s : Finset V) (h : s.card ≤ 3) :
    av (fun x => localF s x ^ 3) =
      if s.card = 3 then 272/243 else if s.card = 2 then 28/27 else 1 := by
  have e : av (fun x => localF s x ^ 3) =
      av fun a => av fun b => av fun c =>
        (av fun d => wt d a * wt d b * wt d c)^s.card := by
    simp only [localF,triple]
    rw [shuffle]
    apply cong; intro a; apply cong; intro b; apply cong; intro c
    simp only [← prod_mul_distrib]
    rw [av_sub s (fun _ d => wt d a * wt d b * wt d c),prod_const]
  rw [e]
  rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 by omega) with h|h|h|h <;>
    norm_num [av_bool,wt,sgn,h]

namespace Host
variable (G : Host V E)
lemma factor_decay_aux (a b : ℕ) (h : a ≤ 3) (k : b ≤ 3) (zero : a ≠ 3 → b = 0) :
    (2:ℝ)^(3*a) * (if a = 3 then (3:ℝ)/4 else 1)^6 *
      (if b = 3 then (272:ℝ)/243 else if b = 2 then 28/27 else 1) ≤
      102 * (if a < 3 then decay^80 else 1) * (if b < 3 then decay^4 else 1) := by
  rcases (show a=0 ∨ a=1 ∨ a=2 ∨ a=3 by omega) with rfl|rfl|rfl|rfl
  · rw [zero (by decide)];norm_num [decay]
  · rw [zero (by decide)];norm_num [decay]
  · rw [zero (by decide)];norm_num [decay]
  · rcases (show b=0 ∨ b=1 ∨ b=2 ∨ b=3 by omega) with rfl|rfl|rfl|rfl <;> norm_num [decay]

lemma factor_decay (s : Finset E) (cap : ∀ i, (G.inc s i).card ≤ 3) :
    (2^s.card * ∏ i, G.coeff s i)^6 *
      (∏ i, av (fun x => localF (G.nb (G.core s) i) x ^ 3)) ≤
        (102:ℝ)^Fintype.card V * decay^(80*(G.light s).card + 4*(G.thin s).card) := by
  let L := G.nb (G.core s)
  have step (i) : (2:ℝ)^(3*(G.inc s i).card) * G.coeff s i ^ 6 *
      av (fun x => localF (L i) x ^ 3) ≤
      102 * (if (G.inc s i).card < 3 then decay^80 else 1) *
       (if (L i).card < 3 then decay^4 else 1) := by
    have d := G.core_cap s cap i
    rw [moment_exact _ d]
    exact factor_decay_aux _ _ (cap i) d (fun h => by simp [G.core_empty s i h,L])
  rw [mul_pow,G.hand,← prod_pow,← prod_mul_distrib,← prod_mul_distrib]
  refine (prod_le_prod (fun i _ => mul_nonneg
    (mul_nonneg (by positivity) (pow_nonneg (by unfold coeff;split <;> norm_num) _))
    (av_nn fun x => pow_nonneg (local_pos _ _).le _)) (fun i _ => step i)).trans ?_
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,← prod_filter,← prod_filter,
      prod_const,prod_const,← pow_mul,← pow_mul,pow_add,← mul_assoc]
  exact le_rfl

variable [Fintype E] [DecidableEq E]
theorem stability : (G.count:ℝ)^6 ≤ 102^Fintype.card V * decay^G.exceptions.card := by
  by_cases z : G.count = 0
  · rw [z,Nat.cast_zero,zero_pow (by decide : 6 ≠ 0)]
    exact mul_nonneg (by positivity) (pow_nonneg decay_pos.le _)
  have bound (i) : (G.inc univ i).card ≤ 4 := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (univ.filter (G.valid univ)).card from Nat.pos_of_ne_zero z)
    have p := (mem_filter.mp hx).2 i (mem_univ i)
    unfold good at p;rw [← split_card _ x];omega
  obtain ⟨s,base,cap,red⟩ := G.reduction
  obtain ⟨S,p,c⟩ := G.charge s cap red bound
  have power : Z (G.core s) G.a G.b ^ 6 ≤ decay^(7*S.card) *
      ∏ i, av (fun x => localF (G.nb (G.core s) i) x ^ 3) := by
    rw [show 6=2*3 by rfl,pow_mul]
    refine (pow_le_pow_left₀ (sq_nonneg _) (cover _ _ _) 3).trans ?_
    rw [G.double_eq]
    refine (packed_bound _ (G.core_cap s cap) (fun i j => G.neigh_symm _ i j) S p).trans ?_
    apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ => av_nn fun _ => pow_nonneg (local_pos _ _).le _)
    rw [pow_mul,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num [decay]) _
  rw [G.mass_univ] at base
  refine (pow_le_pow_left₀ (by positivity) base 6).trans ?_
  rw [mass,G.identity s cap,← mul_assoc,mul_pow]
  refine (mul_le_mul_of_nonneg_left power (by positivity)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (G.factor_decay s cap) (pow_nonneg decay_pos.le _)).trans ?_
  rw [mul_left_comm,← pow_add,add_comm (7*S.card)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one decay_pos.le decay_lt.le c) (by positivity)

end Host
end Stars
