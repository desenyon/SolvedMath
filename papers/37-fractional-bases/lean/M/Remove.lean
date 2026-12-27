module
public import M.Separate
public import M.Bunch

@[expose] public section
noncomputable section
namespace Bases
open Finset Real Modulus Sum Equiv

variable {D I J : Type} [Fintype D] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {W : J → D → ℂ} {V : I → D → ℂ} {b : J → Bool} {p : ℕ}

def Solved (p : ℕ) (V : I → D → ℂ) (b : I → Bool) :=
  0 < (gram V).permanent.re ∧ score p V b ≤ 2 * log (gram V).permanent.re

theorem relabel_solved (p : ℕ) (V : J → D → ℂ) (b : J → Bool) (e : I ≃ J)
    (h : Solved p (V ∘ e) (b ∘ e)) : Solved p V b := by
  unfold Solved at h ⊢
  rwa [score_congr,gram_relabel] at h

theorem combine_ok {u v w a c : ℝ} (hu : 0 < u) (hv : 0 < v) (he : u*v ≤ w)
    (ha : a ≤ 2*log u) (hc : c ≤ 2*log v) : 0 < w ∧ a+c ≤ 2*log w := by
  have hw := log_le_log (mul_pos hu hv) he
  rw [log_mul hu.ne' hv.ne'] at hw
  exact ⟨(mul_pos hu hv).trans_le he,by linarith⟩

omit [DecidableEq J] in
theorem cross_light (hp : Good p) {x : D → ℂ} (hx : normalized x) (hw : ∀ j, normalized (W j))
    (hs : ∀ j, weak false (b j) (overlap x (W j)))
    (hl : (∑ j, overlap x (W j)^4) ≤ cutoff) :
    (∑ j, wgt p false (b j) (overlap x (W j))) ≤ 1/10^12 := by
  rw [←edge_scaled]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl edge_pos.le)
  rw [mul_sum]
  exact sum_le_sum fun j _ => (weak_est' hp (nn _ _) (hs j)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (nn _ _) (cap hx (hw j))
      (by norm_num)) edge_pos.le)

theorem unit_cost (hp : Good p) (hV : ∀ i, normalized (V i)) (i : I) :
    price p V (fun _ => false) i ≤ log (Fintype.card I) := by
  have h : load V i ≤ ∑ _j ∈ univ.erase i, (1:ℝ) :=
    sum_le_sum fun j _ => pow_le_one₀ (nn _ _) (cap (hV i) (hV j))
  rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,nsmul_eq_mul,mul_one,
    Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩),Nat.cast_one] at h
  rw [price,show multi false = 1 from rfl,one_mul]
  exact log_le_log (by have := mass_nn p V (fun _ => false) i;positivity)
    (by linarith [mass_le hp hV (fun _ => false) i])

theorem remove [Nonempty D] (hp : Good p) (hV : ∀ i, normalized (V i))
    (hw : ∀ j, normalized (W j)) (hn : 3 ≤ Fintype.card I)
    (hs : ∀ i j, weak false (b j) (overlap (V i) (W j)))
    (hl : ∀ i, (∑ j, overlap (V i) (W j)^4) ≤ cutoff)
    (hz : ∃ i, ∀ k, 99/100 ≤ overlap (V k) (V i))
    (ih : Solved p W b) :
    Solved p (Sum.elim V W) (Sum.elim (fun _ => false) b) := by
  obtain ⟨i,hz⟩ := hz
  have hb := bunch hn (hV i) hz
  have hq : 0 < (gram V).permanent.re := by
    have hf : 0 < ((Fintype.card I).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hc := prod_pos (s:=univ) (f:=fun k => overlap (V k) (V i))
      (fun k _ => lt_of_lt_of_le (by norm_num) (hz k))
    exact lt_of_lt_of_le (mul_pos hf (pow_pos hc _)) (projection V (hV i))
  have he : (gram V).permanent.re * (gram W).permanent.re ≤
      (gram (Sum.elim V W)).permanent.re :=
    lieb (Sum.elim V W) (Equiv.refl (I ⊕ J))
  obtain ⟨hg,hc⟩ := combine_ok hq ih.1 he hb ih.2
  refine ⟨hg,(combine_price p V W (fun _ => false) b).trans (le_trans ?_ hc)⟩
  have ha : score p V (fun _ => false) ≤ ∑ _i : I, log (Fintype.card I) :=
    sum_le_sum fun k _ => unit_cost hp hV k
  have ht : (∑ k, ∑ j, wgt p false (b j) (overlap (V k) (W j))) ≤
      ∑ _i : I, (1:ℝ)/10^12 := sum_le_sum fun k _ => cross_light hp (hV k) hw (hs k) (hl k)
  rw [sum_const,card_univ,nsmul_eq_mul] at ha ht
  linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card I)]

theorem remove_single [Nonempty D] {x : D → ℂ} (hp : Good p) (hx : normalized x) (a : Bool)
    (hs : ∀ j, overlap x (W j) = 0) (ih : Solved p W b) :
    Solved p (Sum.elim (one x) W) (Sum.elim (fun _ => a) b) := by
  have he : (gram (one x)).permanent.re * (gram W).permanent.re ≤
      (gram (Sum.elim (one x) W)).permanent.re :=
    lieb (Sum.elim (one x) W) (Equiv.refl (Unit ⊕ J))
  rw [one_perm hx,one_mul] at he
  refine ⟨ih.1.trans_le he,(combine_price p (one x) W (fun _ => a) b).trans ?_⟩
  have eq : score p (one x) (fun _ => a) = 0 := by
    simp [score,price,mass]
  have h : p ≠ 0 := by have := hp.1;omega
  have e (j : J) : wgt p a (b j) 0 = 0 := by unfold wgt;split <;> simp [h]
  simp only [eq,one,hs,e,sum_const_zero,mul_zero,zero_add,add_zero]
  linarith [ih.2,log_le_log ih.1 he]

end Bases
