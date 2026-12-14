import Frontiers.Spin
noncomputable section
namespace Four
open Finset Stars
variable {E V : Type} [DecidableEq E] [Fintype E] [DecidableEq V] [Fintype V]
def test (d k l : ℕ) : Bool :=
  let a := transform d k (ok d)
  let b := transform d l (ok d)
  let z := 64*a*b
  let t := (2:ℤ)^d * 2^d
  decide (200 * |z| ≤ pairMoment d k l * t ∧
    (d = 4 ∧ k+l=d → 200 * |z+(-1:ℤ)^l*t| ≤ pairMoment d k l * t))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem tests : (rg 5).all (fun d => (rg d).all fun k => (rg d).all (test d k)) = true := by
  decide +kernel

lemma checked (d k l : ℕ) (hd : d ≤ 5) (hk : k ≤ d) (hl : l ≤ d)
    (c : ℝ) (hc : c = 0 ∨ (d = 4 ∧ k+l=d ∧ c=(-1:ℝ)^l)) :
    |4 * ((transform d k (ok d) : ℝ)/2^d) * ((transform d l (ok d) : ℝ)/2^d) +
      c/16| ≤ (pairMoment d k l : ℝ)/3200 := by
  have h := tests
  simp only [rg,List.all_eq_true,List.mem_range,Nat.lt_succ_iff] at h
  have t := h d hd k hk l hl
  simp only [test,decide_eq_true_eq] at t
  let a : ℝ := transform d k (ok d)
  let b : ℝ := transform d l (ok d)
  let z : ℝ := 2^d*2^d
  have p : 0 < z := by unfold z;positivity
  have r : 200*|64*a*b+c*z| ≤ (pairMoment d k l : ℝ)*z := by
    unfold a b z
    rcases hc with rfl | ⟨h₁,h₂,rfl⟩
    · rw [zero_mul,add_zero]
      exact_mod_cast t.1
    · exact_mod_cast t.2 ⟨h₁,h₂⟩
  have e : 4*(a/2^d)*(b/2^d)+c/16 = (64*a*b+c*z)/(16*z) := by
    unfold z;field_simp;ring
  change |4*(a/2^d)*(b/2^d)+c/16| ≤ _
  rw [e,abs_div,abs_of_pos (by positivity : (0:ℝ)<16*z),div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem majorizes (s : Finset E) (hd : s.card ≤ 5) (u v : Finset E) :
    |pairCoeff (H s) u v| ≤ pairCoeff (major s) u v := by
  by_cases sub : u ⊆ s ∧ v ⊆ s
  · obtain ⟨a,b⟩ := sub
    rw [majorCoeff _ _ _ a b,H_coeff]
    have f : red s = rad s (ok s.card) := rfl
    rw [f,radial _ _ _ a,radial _ _ _ b]
    let c := if s.card = 4 then pairCoeff (diffProd s) u v else 0
    have e : (if s.card = 4 then (1:ℝ)/16 else 0) * pairCoeff (diffProd s) u v = c/16 := by
      unfold c;split <;> ring
    rw [e]
    apply checked _ _ _ hd (card_le_card a) (card_le_card b)
    unfold c;split
    · rename_i h
      exact (diff_coeff _ _ _ a b).imp_right fun e => ⟨h,e⟩
    · exact Or.inl rfl
  rw [pair_out _ _ _ _ (H_local s) sub,pair_out _ _ _ _ (major_local s) sub,abs_zero]

theorem major_bound (G : Host V E) (s : Finset E) (hd : ∀ i, (G.inc s i).card ≤ 5) :
    (av fun x => av (correction G s x)) ≤ crossed (endFlip G) (fun i => major (G.inc s i)) :=
  comparePairs _ (fun i => H (G.inc s i)) _ (fun i => majorizes _ (hd i))
end Four
