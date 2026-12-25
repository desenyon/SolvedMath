import Many.Step
import Many.Growth

noncomputable section
namespace Many
open Real Finset Stars
variable {V E C : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq C]
variable (G : Host V E) {k : ℕ}

def priceSum (k : ℕ) (w : ℝ) (n : ℕ) :=
  ∑ j ∈ range n, (base k ((j:ℝ)+1) + err k w)

structure Schedule (k q : ℕ) (w : ℝ) (a : ℕ → ℝ) : Prop where
  last : a q = 0
  dilute : (R k * w)^2 ≤ 1/2
  neg : ∀ j < q, activity ((j:ℝ)+1) (a j) ≤ 0
  bound : ∀ j < q, exp (activity ((j:ℝ)+1) (a j)) ≤ w
  next : ∀ j < q, a (j+1)-a j ≤ (1/2-exp 1*w)/((j:ℝ)+1)

set_option maxHeartbeats 800000 in
theorem expose (hk : 0 < k) {q : ℕ} {w : ℝ} {a : ℕ → ℝ} (A : Schedule k q w a)
    (P : Finset C) (S : Finset E) (F : Finset (E → C)) (pq : P.card ≤ q)
    (used : ∀ x ∈ F, ∀ e ∈ S, x e ∈ P)
    (few : ∀ x ∈ F, ∀ c ∈ P, ∀ i, ((G.inc S i).filter fun e => x e = c).card ≤ k)
    (agree : ∀ x ∈ F, ∀ y ∈ F, ∀ e ∉ S, x e = y e) :
    (F.card:ℝ) ≤ exp (Fintype.card V * priceSum k w P.card +
      -a P.card * total G S k P.card) := by
  classical
  induction P using Finset.induction_on generalizing S F with
  | empty =>
    by_cases h : F.Nonempty
    · obtain ⟨x,hx⟩ := h
      have no (e : E) : e ∉ S := fun he => notMem_empty _ (used x hx e he)
      have z : S = ∅ := eq_empty_iff_forall_notMem.mpr no
      have b : F.card ≤ 1 := card_le_one.mpr fun u hu v hv => funext fun e => agree u hu v hv e (no e)
      simpa [z,total,slack,Host.inc,priceSum] using (show (F.card:ℝ) ≤ 1 by exact_mod_cast b)
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    exact (exp_pos _).le
  | @insert c P hc ih =>
    rw [card_insert_of_notMem hc] at pq ⊢
    by_cases h : F.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
      exact (exp_pos _).le
    have cap (i : V) : ((G.inc S i).card:ℝ) ≤ (k:ℝ)*(P.card+1) := by
      obtain ⟨x,hx⟩ := h
      have b : (G.inc S i).card ≤ k*(P.card+1) := by
        rw [card_eq_sum_card_fiberwise (s:=G.inc S i) (f:=x) (t:=insert c P)
          (fun e he => used x hx e (mem_filter.mp he).1)]
        refine (sum_le_sum (fun d hd => few x hx d hd i)).trans_eq ?_
        rw [sum_const,smul_eq_mul,card_insert_of_notMem hc,mul_comm]
      exact_mod_cast b
    let fiber (x : E → C) := S.filter fun e => x e = c
    let Y := F.image fiber
    have sub (U) (hu : U ∈ Y) : U ⊆ S := by
      obtain ⟨x,_,rfl⟩ := mem_image.mp hu
      exact filter_subset _ _
    have small (U) (hu : U ∈ Y) (i : V) : (G.inc U i).card ≤ k := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      have z : G.inc (fiber x) i = (G.inc S i).filter (fun e => x e = c) := by
        ext e;simp only [Host.inc,mem_filter,fiber];tauto
      rw [z]
      exact few x hx c (mem_insert_self _ _) i
    have recBound (U) (_hu : U ∈ Y) :
        ((F.filter fun x => fiber x = U).card:ℝ) ≤
          exp (Fintype.card V * priceSum k w P.card) *
          exp (-a P.card * total G (S \ U) k (((P.card:ℝ)+1)-1)) := by
      rw [add_sub_cancel_right,← exp_add]
      apply ih (S \ U) _ (by omega)
      · intro x hx e he
        obtain ⟨m,u⟩ := mem_filter.mp hx
        obtain ⟨t,l⟩ := mem_sdiff.mp he
        rcases mem_insert.mp (used x m e t) with j|j
        · exact False.elim (l (u ▸ (show e ∈ fiber x from mem_filter.mpr ⟨t,j⟩)))
        exact j
      · intro x hx d hd i
        exact (card_le_card (filter_subset_filter _ (G.sub_inc sdiff_subset i))).trans
          (few x (mem_filter.mp hx).1 d (mem_insert_of_mem hd) i)
      · intro x hx y hy e he
        obtain ⟨m,u⟩ := mem_filter.mp hx
        obtain ⟨n,v⟩ := mem_filter.mp hy
        by_cases es : e ∈ S
        · have eu : e ∈ U := by by_contra t;exact he (mem_sdiff.mpr ⟨es,t⟩)
          have ex : e ∈ fiber x := by rw [u];exact eu
          have ey : e ∈ fiber y := by rw [v];exact eu
          exact (mem_filter.mp ex).2.trans (mem_filter.mp ey).2.symm
        exact agree x m y n e es
    have r := sum_le_sum (s:=Y) recBound
    rw [← mul_sum] at r
    have v : P.card < q := pq
    have t := step G S hk (by simp : (1:ℝ) ≤ P.card+1) cap
      (A.neg _ v) (A.bound _ v) A.dilute (A.next _ v) Y sub small
    rw [card_eq_sum_card_image fiber F,Nat.cast_sum]
    refine r.trans ((mul_le_mul_of_nonneg_left t (exp_pos _).le).trans_eq ?_)
    rw [← exp_add,priceSum,priceSum,sum_range_succ,Nat.cast_add,Nat.cast_one]
    congr 1;ring

theorem allGraphs [Fintype C] [Fintype E] (hk : 0 < k) {w : ℝ} {a : ℕ → ℝ}
    (A : Schedule k (Fintype.card C) w a) :
    (Palette.count C k G:ℝ) ≤ exp (Fintype.card V * priceSum k w (Fintype.card C)) := by
  have u := expose G hk A univ univ (univ.filter (Palette.valid C k G)) (by simp)
    (fun _ _ _ _ => mem_univ _) (fun _ h c hc i => (mem_filter.mp h).2 i (mem_univ i) c hc)
    (by simp)
  simpa only [Palette.count,card_univ,A.last,neg_zero,zero_mul,add_zero] using u

theorem growth (C : Type) [Fintype C] [DecidableEq C] [Nonempty C] (hk : 0 < k)
    {w : ℝ} {a : ℕ → ℝ} (A : Schedule k (Fintype.card C) w a) :
    log (Palette.B C k) ≤ priceSum k w (Fintype.card C) := by
  have b : Palette.B C k ≤ exp (priceSum k w (Fintype.card C)) := by
    apply csSup_le (Set.nonempty_Ici.image _)
    rintro _ ⟨n,hn,rfl⟩
    obtain ⟨V,E,v,d,e,f,G,h,r⟩ := Palette.maximum C k n
    have t := allGraphs G hk A
    rw [h,r] at t
    have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
    rw [Palette.formula,exp_le_exp,neg_div,neg_neg,div_le_iff₀ np,mul_comm]
    exact (log_le_iff_le_exp (Palette.mpos C k n)).mpr t
  exact (log_le_iff_le_exp (by rw [Palette.sup_eq];positivity)).mpr b
end Many
