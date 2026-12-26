module
public import Best.History
public import Best.Order

@[expose] public section
noncomputable section
namespace Best
open Equiv Real Finset
abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ
abbrev Order (n : ℕ) := Perm (Fin n)
variable {n k : ℕ}

def weight (A : Mat n) (σ : Order n) := ∏ i, A i (σ i)
def perm (A : Mat n) := ∑ σ, weight A σ

structure Table (a x : Fin k → ℝ) (n : ℕ) where
  A : Mat n
  M : Finset (Fin n)
  slot : Fin n → Fin k → Fin n
  score : Mat n
  pos : ∀ t, 0 < a t
  nn : ∀ i j, 0 ≤ A i j
  inj : ∀ i ∈ M, Function.Injective (slot i)
  ent : ∀ i ∈ M, ∀ t, A i (slot i t) = a t
  cover : ∀ i ∈ M, ∀ j, 0 < A i j → ∃ t, slot i t = j
  val : ∀ i ∈ M, ∀ t, score i (slot i t) = exp (x t)
  outside : ∀ i ∈ M, ∀ j, A i j = 0 → score i j = 0
  plain : ∀ i ∉ M, score i = A i

variable {a x : Fin k → ℝ} (D : Table a x n)

def live := univ.filter fun σ => 0 < weight D.A σ
def rank (π : Order n) (i : Fin n) := (π i).val + (if i ∈ D.M then n else 0)
def past (π : Order n) (i : Fin n) := prior (rank D π) i
def used (π : Order n) (i : Fin n) (σ : Order n) (j : Fin n) :=
  i ∈ D.M ∧ π (σ.symm j) < π i

open scoped Classical in
def available (π : Order n) (i : Fin n) (σ : Order n) :=
  univ.filter fun j => ¬used D π i σ j
def denom (π : Order n) (σ : Order n) (i : Fin n) :=
  ∑ j ∈ available D π i σ, D.score i j
def ref (π : Order n) (σ : Order n) (i : Fin n) :=
  D.score i (σ i) / denom D π σ i
def act (π : Order n) (σ : Order n) (i : Fin n) :=
  chance (live D) (weight D.A) (past D π i) σ i

theorem rank_inj (π : Order n) : Function.Injective (rank D π) := by
  intro i j h
  apply π.injective
  apply Fin.ext
  unfold rank at h
  split_ifs at h <;> omega

theorem past_mark (π : Order n) {i u : Fin n} (hi : i ∈ D.M) :
    u ∈ past D π i ↔ u ∉ D.M ∨ π u < π i := by
  simp only [past,in_prior,rank,hi,↓reduceIte]
  by_cases hu : u ∈ D.M
  · simp [hu]
  · simp [hu]; omega

theorem live_weight (σ : Order n) (hσ : σ ∈ live D) : 0 < weight D.A σ :=
  (mem_filter.mp hσ).2

theorem live_iff (σ : Order n) :
    σ ∈ live D ↔ ∀ i, 0 < D.A i (σ i) := by
  constructor
  · intro h i
    rcases (D.nn i (σ i)).eq_or_lt with e|e
    · exact ((live_weight D σ h).ne' (prod_eq_zero (mem_univ i) e.symm)).elim
    exact e
  · intro h; exact mem_filter.mpr ⟨mem_univ _,prod_pos fun i _ => h i⟩

theorem sum_live : ∑ σ ∈ live D, weight D.A σ = perm D.A := by
  apply sum_subset (filter_subset _ _)
  intro σ _ hs
  have hh : ¬0 < weight D.A σ := fun h => hs (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact le_antisymm (not_lt.mp hh) (prod_nonneg fun i _ => D.nn _ _)

theorem score_pos {i j : Fin n} (h : 0 < D.A i j) : 0 < D.score i j := by
  by_cases hi : i ∈ D.M
  · obtain ⟨t,rfl⟩ := D.cover i hi j h
    rw [D.val i hi]; exact exp_pos _
  rw [D.plain i hi]; exact h

theorem score_nn (i j : Fin n) : 0 ≤ D.score i j := by
  rcases (D.nn i j).eq_or_lt with e|e
  · by_cases hi : i ∈ D.M
    · rw [D.outside i hi j e.symm]
    rw [D.plain i hi]; exact D.nn _ _
  exact (score_pos D e).le

@[simp] theorem mem_available (π σ : Order n) (i j : Fin n) :
    j ∈ available D π i σ ↔ ¬used D π i σ j := by
  classical
  simp [available]

theorem own (π σ : Order n) (i : Fin n) : σ i ∈ available D π i σ := by
  simp [used]

theorem denom_pos (π : Order n) {σ : Order n} (hσ : σ ∈ live D) (i : Fin n) :
    0 < denom D π σ i :=
  (score_pos D ((live_iff D σ).mp hσ i)).trans_le
    (single_le_sum (fun j _ => score_nn D i j) (own D π σ i))

theorem ref_pos (π : Order n) {σ : Order n} (hσ : σ ∈ live D) (i : Fin n) :
    0 < ref D π σ i :=
  div_pos (score_pos D ((live_iff D σ).mp hσ i)) (denom_pos D π hσ i)

theorem act_pos (π : Order n) {σ : Order n} (hσ : σ ∈ live D) (i : Fin n) :
    0 < act D π σ i := chance_pos _ _ (live_weight D) _ hσ _

theorem same_available (π σ τ : Order n) (i : Fin n)
    (hh : hist (past D π i) τ = hist (past D π i) σ) :
    available D π i τ = available D π i σ := by
  have hf (u v : Order n) (h : hist (past D π i) u = hist (past D π i) v) (j : Fin n)
      (hu : used D π i u j) : used D π i v j := by
    have he := (hist_eq _ _ _).mp h (u.symm j) ((past_mark D π hu.1).mpr (Or.inr hu.2))
    rw [apply_symm_apply] at he
    unfold used
    rw [show v.symm j = u.symm j by conv_lhs => rw [he,symm_apply_apply]]
    exact hu
  ext j
  exact (mem_available D π τ i j).trans ((not_congr ⟨hf τ σ hh j,hf σ τ hh.symm j⟩).trans
    (mem_available D π σ i j).symm)

theorem ref_bound (π : Order n) (i : Fin n) :
    ∑ σ ∈ live D, weight D.A σ * (ref D π σ i / act D π σ i) ≤ perm D.A := by
  classical
  rw [←sum_live D]
  refine refine_bound _ _ (live_weight D) _ i (fun σ => ref D π σ i) ?_
  intro σ hs
  refine ⟨fun j => if j ∈ available D π i σ then D.score i j / denom D π σ i else 0,?_,?_,?_⟩
  · intro j; dsimp only; split
    · exact div_nonneg (score_nn D i j) (denom_pos D π hs i).le
    · exact le_rfl
  · rw [←sum_filter,filter_mem_eq_inter,univ_inter]
    simp only [div_eq_mul_inv,←sum_mul]
    exact (mul_inv_cancel₀ (denom_pos D π hs i).ne').le
  · intro τ hτ
    have h := same_available D π σ τ i (mem_filter.mp hτ).2
    have he : denom D π τ i = denom D π σ i := by unfold denom; rw [h]
    have hj : τ i ∈ available D π i σ := h ▸ own D π τ i
    simp only [ref,he,hj,↓reduceIte]
end Best
