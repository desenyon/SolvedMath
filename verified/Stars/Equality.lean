import Stars.Stability
import Stars.Component
noncomputable section
namespace Stars
open Finset
namespace Host
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : Host V E)

lemma all_blocks (n : ℕ) (sz : Fintype.card V = n) (h : ∀ i, covered (G.nb univ) i) :
    G.count^6 = 102^n := by
  induction n using Nat.strong_induction_on generalizing V E with
  | h n ih =>
    rcases isEmpty_or_nonempty V with emptyV|existsV
    · haveI : IsEmpty E := ⟨fun e => isEmptyElim (G.a e)⟩
      have c : G.count = 1 := by
        have full : univ.filter (G.valid univ) = univ := by
          ext x;simp [valid]
        rw [count,full,card_univ,Fintype.card_fun,(Fintype.card_eq_zero_iff.mpr (inferInstance : IsEmpty E)),pow_zero]
      simp [c,← sz]
    · obtain ⟨i⟩ := existsV
      obtain ⟨A,B,_,m⟩ := h i
      have order := (G.order_rest m).trans sz
      let H := G.rest (A ∪ B)
      have u : ∀ j, covered (H.nb univ) j := fun j => G.rest_covered m j (h _)
      have k := ih (Fintype.card (Rest (A ∪ B))) (by omega) H rfl u
      rw [G.remove_block m,mul_pow,k,← pow_add,order]

theorem equality :
    G.count^6 = 102^Fintype.card V ↔ ∀ i, covered (G.nb univ) i := by
  classical
  refine ⟨?_,G.all_blocks _ rfl⟩
  intro e i
  by_contra k
  have c : 0 < G.exceptions.card :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,k⟩⟩
  have lt := pow_lt_one₀ decay_pos.le decay_lt c.ne'
  have realEq : (G.count:ℝ)^6 = 102^Fintype.card V := by exact_mod_cast e
  have bad := G.stability
  rw [realEq] at bad
  exact (not_lt_of_ge bad) (mul_lt_of_lt_one_right (by positivity) lt)

end Host

theorem combine {m n x y : ℕ} (hx : x ∈ attainable m) (hy : y ∈ attainable n) :
    x*y ∈ attainable (m+n) := by
  obtain ⟨V,E,hV,h1,hE,h2,G,rfl,rfl⟩ := hx
  obtain ⟨U,D,hU,h3,hD,h4,H,rfl,rfl⟩ := hy
  exact ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,
    G.join H,Fintype.card_sum, G.count_join H⟩

lemma block_possible : 102 ∈ attainable 6 :=
  ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,block,by simp [B3],block_count⟩

lemma attach_block (n : ℕ) : 102 * M n ≤ M (n+6) := by
  rw [Nat.add_comm]
  exact le_csSup (bounded _) (combine block_possible (maximum_attained _))

end Stars
