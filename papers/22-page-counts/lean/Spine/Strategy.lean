module
public import Spine.Rules

@[expose] public section
namespace Spine
open Finset Real
variable {C : Type} [Fintype C] [Inhabited C] [DecidableEq C] {k d n : ℕ} {b : Bool}

def avoid (v : Fin n → Fin d) :=
  Fintype.piFinset fun j => univ.erase (v j)

noncomputable def miss (d n : ℕ) : ℝ := (((d:ℝ)-1)/d)^n

theorem avoid_size (hd : 0 < d) (v : Fin n → Fin d) :
    (#(avoid v):ℝ) = miss d n * Fintype.card (Fin n → Fin d) := by
  simp only [avoid,Fintype.card_piFinset,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin,prod_const,Fintype.card_fun,miss,Nat.cast_pow,
    Nat.cast_sub hd,Nat.cast_one]
  rw [← mul_pow,div_mul_cancel₀ _ (by positivity)]

theorem miss_pos (hd : 0 < d) : 0 ≤ miss d n := by
  have h : (1:ℝ) ≤ d := by exact_mod_cast hd
  exact pow_nonneg (div_nonneg (by linarith) (by positivity)) n

theorem response (p : Fin n → (Fin k → C) → C)
    (h : ∀ y : Fin n → C, ∃ S : Family C k, (∀ T ⊆ S, ¬ deficient T) ∧
      ∀ x ∈ states b C k, (∀ j, y j ∈ pool b x) → (∀ j, p j x ≠ y j) → x ∈ S) :
    Can b C k n := by
  have h' : ∀ y : Fin n → C, ∃ f : View C k → C,
      ∀ x ∈ states b C k, (∀ j, y j ∈ pool b x) → (∀ j, p j x ≠ y j) →
      ∃ i, f ⟨i,hide i x⟩ = x i := by
    intro y
    obtain ⟨S,hs,hw⟩ := h y
    obtain ⟨f,hf⟩ := match_spine S hs
    exact ⟨f,fun x hx hy hp => hf x (hw x hx hy hp)⟩
  choose f hf using h'
  refine ⟨p,fun i x y => f y ⟨i,hide i x⟩,?_,?_⟩
  · intro i x z y he
    dsimp only
    rw [hide_iff.mpr he]
  intro x hx y hy
  by_cases he : ∃ j, p j x = y j
  · exact Or.inl he
  exact Or.inr (hf y x hx hy (not_exists.mp he))

theorem finite_win (hq : Fintype.card C = palette b k d) (hd : 0 < d) (hk : 0 < k)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) (hkt : 1 ≤ t*k)
    (hp : miss d n*d ≤ (1-6*t)*k)
    (hl : log (Fintype.card C) ≤ t^2*k/2)
    (hb : ((n:ℝ)+1)*(k*d) ≤ t*(k:ℝ)^k) : Can b C k n := by
  let _ : NeZero d := ⟨hd.ne'⟩
  obtain ⟨L,hL⟩ := decode_exists hq
  have h : ∀ x a, ∃ j : Fin d, x ∈ states b C k → a ∈ pool b x → L x j = a := by
    intro x a
    by_cases he : x ∈ states b C k ∧ a ∈ pool b x
    · obtain ⟨j,hj⟩ := hL x he.1 a he.2
      exact ⟨j,fun _ _ => hj⟩
    exact ⟨0,fun hx ha => (he ⟨hx,ha⟩).elim⟩
  choose E hE using h
  let B := fun (y : Fin n → C) (x : Fin k → C) => avoid (fun j => E x (y j))
  obtain ⟨u,hu⟩ := pack B (legal_cap hq) (fun _ _ => (avoid_size hd _).le)
    hk ht ht' hkt (miss_pos hd) hp hl hb
  apply response (fun j x => L x (u x j))
  intro y
  refine ⟨hits (B y) (states b C k) u,hu y,?_⟩
  intro x hx hy hg
  refine mem_filter.mpr ⟨hx,?_⟩
  apply Fintype.mem_piFinset.mpr
  intro j
  refine mem_erase.mpr ⟨?_,mem_univ _⟩
  intro he
  apply hg j
  rw [he,hE x _ hx (hy j)]
