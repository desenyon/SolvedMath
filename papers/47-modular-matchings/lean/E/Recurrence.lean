module
public import E.Local

@[expose] public section
noncomputable section
namespace Expo
open Finset Function
open scoped Classical
variable {V R : Type} [Fintype V] [DecidableEq V] [CommRing R] [Fintype R]
    {W : AddSubgroup R} {M : Mix} {r m k : ℕ} {C D : Finset V}

theorem clash_bound {a : ℝ} (b : Bound M R k m a) (d : Decays r W)
    (cd : D.card = m*(r+2)+k+1) (p : Weights V (Dist R)) (hp : ∀ E, Allowed M (p E))
    {i j : V} (hi : i ∈ D) (ne : i ≠ j) :
    pr (joint p) (Clash r (m*(r+2)) W D i j) ≤ a := by
  let g := Bad r (m*(r+2)) W (D.erase i)
  have u : pr (joint (mixed i j p)) g ≤ a :=
    b V r W d _ (by rw [card_erase_of_mem hi,cd,Nat.add_sub_cancel]) _ (mixed_ok i j p hp)
  have h : ∀ A B : Weights V R, (∀ E, i ∉ E → A E = B E) → ind (g A) = ind (g B) := by
    intro A B t
    have w (S) (hs : S ⊆ D.erase i) : pm (r+2) A S = pm (r+2) B S :=
      pm_congr (fun E he => t E (fun e => notMem_erase i D (hs (he e))))
    congr 1
    exact propext ⟨fun l S hs c => (w S hs) ▸ l S hs c,fun l S hs c => (w S hs).symm ▸ l S hs c⟩
  rw [pr,← merge_avg i j p _ h] at u
  refine le_trans ?_ u
  exact pr_mono _ (fun A t => clash_bad W A hi ne t)

theorem hits_bound {a : ℝ} (ha : 0 ≤ a) (b : Bound M R k m a) (d : Decays r W)
    (cd : D.card = m*(r+2)+k+1) (p : Weights V (Dist R)) (hp : ∀ E, Allowed M (p E))
    (dis : Disjoint C D) (c : C.card = r) :
    avg (joint p) (fun A => hits (slice r (m*(r+2)) W C D A)) ≤ size D + size D^2 * a := by
  let v := slice r (m*(r+2)) W C D
  have u (i j : D) : pr (joint p) (fun A => v A i = v A j) ≤ ind (i=j) + a := by
    by_cases w : i = j
    · rw [yes w]
      exact (pr_le _ _).trans (le_add_of_nonneg_right ha)
    rw [no w,zero_add]
    apply le_trans _ (clash_bound b d cd p hp i.property (j:=j.val) (fun t => w (Subtype.ext t)))
    exact pr_mono _ (fun A eq => slice_clash W A dis c i j eq)
  simp only [hits,avg_sum]
  apply le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => u i j)
  have w (i : D) : ∑ j, ind (i=j) = 1 := by
    rw [sum_eq_single_of_mem i (mem_univ _) (fun _ _ h => no (Ne.symm h)),yes rfl]
  simp only [sum_add_distrib,w,sum_const,nsmul_eq_mul,card_univ,mul_one,size]
  exact le_of_eq (by ring)

omit [Fintype V] in
theorem split_set {U : Finset V} {s : ℕ} (h : U.card = s+(r+2)+k) :
    ∃ (x : V) (C D : Finset V), x ∉ C ∪ D ∧ Disjoint C D ∧ C.card = r ∧
      D.card = s+k+1 ∧ U = insert x (C ∪ D) := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨C,t,ct⟩ := exists_subset_card_eq (show r ≤ (U.erase x).card by
    rw [card_erase_of_mem hx];omega)
  exact ⟨x,C,U.erase x \ C,by rw [union_sdiff_of_subset t];exact notMem_erase _ _,
    disjoint_sdiff,ct,by rw [card_sdiff_of_subset t,card_erase_of_mem hx];omega,
    by rw [union_sdiff_of_subset t,insert_erase hx]⟩

theorem recurrence (hk : 0 < k) {a b e : ℝ} (ha : 0 ≤ a)
    (h : Bound M R k m a) (g : Bound M R (k+1) m b) (he : 0 < e) :
    Bound M R k (m+1) (M.c*a + (1-M.c)*b + 3*e + (M.c+2*M.bound e)/(m+1:ℝ)) := by
  intro V _ _ r W d U hu p hp
  rw [Nat.succ_mul] at hu ⊢
  obtain ⟨x,C,D,hx,dis,c,cd,rfl⟩ := split_set hu
  have h₁ := hits_bound ha h d cd p hp dis c
  have h₂ := g V r W d D (by omega) p hp
  have t := avg_le (joint p) (fun A =>
    point M W A p hp hx dis c (s:=m*(r+2)) (by omega) d he)
  simp only [avg_mul,avg_add,avg_const] at t
  rw [pr,block_sample p (fun E => x ∈ E)]
  have lb : (m:ℝ)+1 ≤ size D := by
    unfold size
    rw [Fintype.card_coe]
    exact_mod_cast (show m+1 ≤ D.card by rw [cd,Nat.mul_add];omega)
  have npos : 0 < size D := lt_of_lt_of_le (by positivity) lb
  have a₁ := mul_le_mul_of_nonneg_left h₁ M.c_nn
  have a₂ := mul_le_mul_of_nonneg_left h₂
    (mul_nonneg (sub_nonneg.mpr M.c_lt.le) (sq_nonneg (size D)))
  unfold pr at a₂
  apply le_trans _ (add_le_add_right (div_le_div_of_nonneg_left
    (add_nonneg M.c_nn (by positivity)) (by positivity) lb) _)
  apply le_of_mul_le_mul_left _ (pow_pos npos 2)
  apply le_trans t
  have w (u : ℝ) : size D ^ 2 * (u / size D) = size D * u := by field_simp
  rw [mul_add (size D ^ 2),w]
  linarith
