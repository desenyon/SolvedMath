module
public import M.Cut
public import M.Balance
@[expose] public section
noncomputable section
namespace Bethe
open Matrix Finset Real Spectral
open scoped ComplexOrder
set_option maxHeartbeats 1800000

def Bound (I : Type*) [Fintype I] [DecidableEq I] :=
    ∀ A : I → Sq I, (∀ i, (A i).PosSemidef) →
    0 ≤ (disc A).re ∧ (disc A).re^2 ≤ ∏ i, F (A i)

variable {I : Type*} [Fintype I] [DecidableEq I] {A : I → Sq I}

theorem one_slot (ih : ∀ i : I, Bound (Gone i)) (p : ∀ i, (A i).PosSemidef)
    (i : I) {V : Sq I} (v : Orth V) (k : I) :
    0 ≤ (slot A i (proj (V.col k))).re := by
  obtain ⟨U,u,e⟩ := v.rebase k i
  rw [← e,slot_proj A i u]
  exact (ih i _ (fun j => cut_psd U i (p j))).1

theorem positive [Nonempty I] (ih : ∀ i : I, Bound (Gone i)) (p : ∀ i, (A i).PosSemidef) :
    0 ≤ (disc A).re := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨V,a,v,d,e⟩ := spectral (p i)
  rw [← slot_self A i,e,rep_sum,map_sum,Complex.re_sum]
  refine sum_nonneg fun j _ => ?_
  rw [map_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_nonneg (d j) (one_slot ih p i v j)

def Top (M : Sq I) (m : ℝ) :=
  ∃ (U : Sq I) (a : I → ℝ) (k : I), Orth U ∧ Simplex a ∧ M = rep U a ∧
    (∀ j, a j ≤ a k) ∧ m = a k

theorem State.top [Nonempty I] {M : Sq I} (s : State M) : ∃ m, Top M m := by
  obtain ⟨U,a,u,d,e⟩ := s.spectral
  obtain ⟨k,_,h⟩ := exists_max_image univ a univ_nonempty
  exact ⟨a k,U,a,k,u,d,e,fun j => h j (mem_univ _),rfl⟩

theorem Top.cut {M U : Sq I} {m r : ℝ} (t : Top M m)
    (u : Orth U) (i : I) (hr : r ≤ rate M m) :
    F (Bethe.cut U i M) ≤ F M * exp (-r*tau M (proj (U.col i))) := by
  obtain ⟨V,a,k,v,d,rfl,hk,rfl⟩ := t
  refine (cut_bound v d k hk u i).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr)
      ((v.state d).tau_nonneg (u.axis i)))) (v.state d).F_pos.le)

theorem Peak.product (p : Peak A) (ne : (disc A).re ≠ 0) (i : I) {U : Sq I} (u : Orth U)
    {m : I → ℝ} (t : ∀ j, Top (A j) (m j)) {r : ℝ} (hr : ∀ j, r ≤ rate (A j) (m j)) :
    (∏ j : Gone i, F (cut U i (A j))) ≤
      (∏ j : Gone i, F (A j)) * exp (-r*(1-tau (A i) (proj (U.col i)))) := by
  have k := prod_le_prod₀ (s:=univ) (f:=fun j : Gone i => F (cut U i (A j)))
    (fun j _ => F_nonneg (cut_psd U i (p.state j).1))
    (fun j _ => (t j).cut u i (hr j))
  rw [prod_mul_distrib,← Real.exp_sum,← mul_sum] at k
  have e : ∑ j : Gone i, tau (A j) (proj (U.col i)) = 1-tau (A i) (proj (U.col i)) := by
    rw [← Finset.sum_subtype (univ.erase i) (p:=fun j => j ≠ i) (f:=fun j => tau (A j) (proj (U.col i))) (by simp),sum_erase_eq_sub (mem_univ i),
      p.frame ne (u.axis i)]
  rwa [e] at k

theorem close_step {D L H S R P : ℝ} (hp : 0 < P) (hh : 0 ≤ H) (hs : 0 ≤ S)
    (e : L*(2*H) = D*P) (l : L^2 ≤ S*R) (k : R*(4*H) ≤ P^2) :
    D^2 ≤ H*S := by
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  rw [← mul_pow,← e,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right l (sq_nonneg (2*H)),
    mul_le_mul_of_nonneg_left k (mul_nonneg hh hs)]

theorem Peak.step [Nonempty I] (ih : ∀ i : I, Bound (Gone i)) (p : Peak A) :
    (disc A).re^2 ≤ ∏ i, F (A i) := by
  by_cases ne : (disc A).re = 0
  · rw [ne];simpa using (pos_prod p.state).le
  choose m t using fun j => (p.state j).top
  obtain ⟨i,_,hr⟩ := exists_min_image univ (fun j => rate (A j) (m j)) univ_nonempty
  obtain ⟨V,a,k,v,d,ea,hk,em⟩ := t i
  obtain ⟨U,u,e⟩ := v.rebase k i
  have row := d.row k hk
  have prod := p.product ne i u t (r:=rate (A i) (m i)) (fun j => hr j (mem_univ j))
  have hl : (slot A i (proj (V.col k))).re^2 ≤
      (∏ j : Gone i, F (A j))*exp (-rate (A i) (m i)*(1-tau (A i) (proj (U.col i)))) := by
    rw [← e,slot_proj A i u]
    exact (ih i _ (fun j => cut_psd U i (p.state j).1)).2.trans prod
  have f : (∏ j, F (A j)) = F (A i)*(∏ j : Gone i, F (A j)) := by
    rw [← Finset.prod_subtype (univ.erase i) (p:=fun j => j ≠ i) (f:=fun j => F (A j)) (by simp),mul_prod_erase _ (fun j => F (A j)) (mem_univ i)]
  rw [f]
  refine close_step (by linarith [row.hp,row.mp]) (p.state i).F_pos.le
    (prod_nonneg fun j _ => (p.state j).F_pos.le) (p.eig ne i v ea k row.mp) hl ?_
  rw [e,ea,em,v.tau_own,sub_sub_cancel,rate,v.rt_pow,v.rt_pow,v.F_eq d]
  exact row.finish
end Bethe
