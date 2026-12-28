module
public import E.CountPM

@[expose] public section
noncomputable section
namespace Expo
open Finset Function
open scoped Classical

theorem mod_match (q : ℕ) (hq : 2 ≤ q) (t : ℝ) (ht : 0 < t) (hs : t ≤ 1/2)
    (a : ℝ) (ha : 0 < a) :
    ∃ N : ℕ, ∀ n d k : ℕ, N ≤ n → 2 ≤ d → 2 ≤ k → n = k*d → (d = 2 → Odd q) →
      ∀ p : ↥(edges (Fin n) d) → ℝ, (∀ E, t ≤ p E ∧ p E ≤ 1-t) → ∀ z : ZMod q,
      |(∑ H : ↥(edges (Fin n) d) → Bool,
        (∏ E, if H E then p E else 1-p E) * ind ((number H : ZMod q) = z)) - 1 / (q : ℝ)| < a := by
  let _ : NeZero q := ⟨by omega⟩
  let _ : Fact (1 < q) := ⟨hq⟩
  have v : 1 ≤ size (ZMod q) := by unfold size;rw [ZMod.card];exact_mod_cast (by omega : 1 ≤ q)
  have w := size_pos (ZMod q)
  let M : Mix := ⟨t / size (ZMod q), div_pos ht w, (div_le_one w).mpr (by linarith)⟩
  obtain ⟨L,h⟩ := uniform_limit M (ZMod q) (half_pos ha)
  refine ⟨(L+2)^2,fun n d k hn hd hk eq hq' p hp z => ?_⟩
  obtain ⟨r,rfl⟩ : ∃ r, d = r+2 := ⟨d-2,by omega⟩
  obtain ⟨m,rfl⟩ : ∃ m, k = m+2 := ⟨k-2,by omega⟩
  have u : L ≤ m+r := by
    by_contra! g
    have b := Nat.mul_lt_mul_of_lt_of_lt (show m+2 < L+2 by omega) (show r+2 < L+2 by omega)
    rw [eq,pow_two] at hn
    exact b.not_ge hn
  let s := edges (Fin n) (r+2)
  let f (E : Finset (Fin n)) := if e : E ∈ s then p ⟨E,e⟩ else t
  have hf (E) : t ≤ f E ∧ f E ≤ 1-t := by
    unfold f
    split
    · exact hp _
    exact ⟨le_rfl,by linarith⟩
  let l (E) := coin (f E) (by have g := hf E; constructor <;> linarith)
  have hl (E) : Allowed M (law (ZMod q) (l E)) := by
    apply coin_allowed
    intro b
    have e : size (ZMod q) * M.t = t := mul_div_cancel₀ _ w.ne'
    rw [e]
    have g := hf E
    cases b <;> simp only [l,coin,Bool.false_eq_true,↓reduceIte] <;> linarith
  have y := h (Fin n) m r u (suitable_mod (fun e => hq' (by omega))) univ
    (by rw [card_univ,Fintype.card_fin];exact eq) _ hl z
  rw [distribution,size,ZMod.card] at y
  refine lt_of_eq_of_lt ?_ (y.trans_lt (half_lt_self ha))
  congr 3
  funext H
  congr 1
  apply prod_congr rfl
  intro E _
  simp only [l,coin,f]
  rw [dite_eq_left (show E.val ∈ s from E.property)]
