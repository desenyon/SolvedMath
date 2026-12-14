import Stars.Factors
noncomputable section
namespace Stars
open Finset
variable {V : Type} [DecidableEq V] [Fintype V]
variable (L : V → Finset V)

def avgF (s : Finset V) (x : V → Bool) (j : V) := rt (part s (localF (L j)) x)
def W (s : Finset V) (x : V → Bool) := ∏ j, avgF L s x j
def total (s : Finset V) := av (W L s)
lemma avgF_pos (s x j) : 0 < avgF L s x j :=
  Real.rpow_pos_of_pos (av_pos fun _ => pow_pos (local_pos _ _) _) _
lemma avgF_cube (s x j) : avgF L s x j ^ 3 = part s (localF (L j)) x :=
  rt_cube (av_nn fun _ => pow_nonneg (local_pos _ _).le _)
lemma avgF_step (s : Finset V) (i) (hi : i ∉ s) (x j) :
    avgF L s x j ^ 3 + avgF L s (flip i x) j ^ 3 = 2 * avgF L (insert i s) x j ^ 3 := by
  simp only [avgF_cube,part_step s i hi]

lemma avgF_fixed (s : Finset V) (j : V) (h : ∀ i ∈ s, i ∉ L j) (x) :
    avgF L s x j = localF (L j) x := by
  have e (y : V → Bool) : localF (L j) (mix s x y) = localF (L j) x := by
    apply cong;intro b
    apply prod_congr rfl; intro i hi
    simp [mix,show i ∉ s from fun k => h i k hi]
  simp [avgF,part,e,cube_rt (local_pos _ _).le]

lemma avgF_flip (s : Finset V) (i j : V) (hi : i ∉ L j) (x) :
    avgF L s (flip i x) j = avgF L s x j := by
  unfold avgF part;apply congrArg rt;apply cong;intro y
  congr 1;apply cong;intro b;apply prod_congr rfl;intro t ht
  simp [mix,flip,shift,show t ≠ i from fun e => hi (e ▸ ht)]

lemma avgF_bounds (d : ∀ i, (L i).card ≤ 3) (s x j) :
    8/9 ≤ avgF L s x j ∧ avgF L s x j ≤ 4/3 := by
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (avgF_pos L s x j).le
    rw [avgF_cube,← av_const (X:=V → Bool) ((8/9:ℝ)^3)]
    exact av_mono fun y => pow_le_pow_left₀ (by norm_num) (local_range _ (d j) _).1 _
  · apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by norm_num : (0:ℝ) ≤ 4/3)
    rw [avgF_cube,← av_const (X:=V → Bool) ((4/3:ℝ)^3)]
    exact av_mono fun y => pow_le_pow_left₀ (local_pos _ _).le (local_range _ (d j) _).2 _

variable (d : ∀ i, (L i).card ≤ 3) (sy : ∀ i j, i ∈ L j → j ∈ L i)
include d sy
lemma W_flip (s i x) : W L s x ≤ 4 * W L s (flip i x) := by
  let r (j : V) : ℝ := if j ∈ L i then 3/2 else 1
  have b (j) : avgF L s x j ≤ r j * avgF L s (flip i x) j := by
    by_cases h : j ∈ L i
    · simp only [r,if_pos h];linarith [(avgF_bounds L d s x j).2,
        (avgF_bounds L d s (flip i x) j).1]
    · simp [r,h,avgF_flip L s i j (fun k => h (sy _ _ k))]
  have c : ∏ j, r j ≤ 4 := by
    simp only [r,← prod_filter,prod_const,filter_mem_eq_inter,univ_inter]
    have := d i
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3/2) this).trans (by norm_num)
  unfold W
  refine (prod_le_prod (fun j _ => (avgF_pos L s x j).le) (fun j _ => b j)).trans ?_
  rw [prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right c (prod_nonneg fun j _ => (avgF_pos ..).le)

lemma W_step (s i) (hi : i ∉ s) (x) :
    W L s x + W L s (flip i x) ≤ 2 * W L (insert i s) x := by
  exact localHolder (L i) (d i) _ _ _ (avgF_pos L s x) (avgF_pos L s (flip i x))
    (avgF_pos L (insert i s) x) (avgF_step L s i hi x)
    (fun j hj => (avgF_flip L s i j (fun k => hj (sy _ _ k)) x).symm)

lemma total_mono (s u : Finset V) (h : s ⊆ u) : total L s ≤ total L u := by
  induction u using Finset.strongInductionOn with
  | _ u ih =>
    by_cases e : s = u
    · rw [e]
    obtain ⟨i,hi,ho⟩ := (ssubset_iff_of_subset h).mp (ssubset_of_subset_of_ne h e)
    have b := av_mono (W_step L d sy (u.erase i) i (not_mem_erase i u))
    rw [av_add,av_flip i (W L (u.erase i)),av_mul,insert_erase hi] at b
    have k : s ⊆ u.erase i := fun j hj => mem_erase.mpr ⟨fun p => ho (p ▸ hj),h hj⟩
    exact (ih _ (erase_ssubset hi) k).trans (by unfold total;linarith)
end Stars
