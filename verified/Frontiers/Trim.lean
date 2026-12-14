import Frontiers.Colored
import Frontiers.Growth
/-! Isolates do not change validity. Restrict to the positive-degree subtype
before taking the supremum over hosts. -/
noncomputable section
namespace Palette
open Ice Stars Real Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (C : Type) [Fintype C] [DecidableEq C] (k : ℕ) (G : Host V E)

abbrev active := {i : V // 0 < degree G i}

def trim : Host (active G) E where
  a e := ⟨G.a e,card_pos.mpr ⟨e,by simp [Host.inc]⟩⟩
  b e := ⟨G.b e,card_pos.mpr ⟨e,by simp [Host.inc]⟩⟩
  loopless e := fun h => G.loopless e (congrArg Subtype.val h)
  simple e f h := by
    apply G.simple
    simpa only [Set.image_insert_eq,Set.image_singleton] using congrArg (Set.image (Subtype.val : active G → V)) h

omit [Fintype V] [DecidableEq E] in
lemma trim_inc (i : active G) : (trim G).inc univ i = G.inc univ i.val := by
  ext e;simp [Host.inc,trim,Subtype.ext_iff]

lemma trim_count : count C k G ≤ count C k (trim G) := by
  apply card_le_card;intro x hx
  apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩
  intro i _ c hc;rw [trim_inc]
  exact (mem_filter.mp hx).2 i.val (mem_univ _) c hc

omit [Fintype V] [DecidableEq E] in
lemma trim_positive (i : active G) : 0 < degree (trim G) i := by
  unfold degree;rw [trim_inc];exact i.property

theorem host_upper (hq : 2 ≤ Fintype.card C) {u : ℝ} (hu : 1 ≤ u)
    (b : ∀ d : ℕ, 0 < d → d ≤ k*Fintype.card C →
      localBound (Fintype.card C) (k*Fintype.card C) d ≤ u) :
    (count C k G : ℝ) ≤ u ^ Fintype.card V := by
  have up : 0 < u := by linarith
  by_cases h : count C k (trim G) = 0
  · rw [Nat.eq_zero_of_le_zero ((trim_count C k G).trans h.le),Nat.cast_zero];positivity
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero h : 0 < count C k (trim G))
  have a := finite_upper C k (trim G) hq (trim_positive G)
  refine (Nat.cast_le.mpr (trim_count C k G)).trans (a.trans ?_)
  have v : Fintype.card (active G) ≤ Fintype.card V :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  refine le_trans (b:=∏ _ : active G, u) (prod_le_prod ?_ ?_) ?_
  · intro i _
    have := term_pos hq (k*Fintype.card C-degree (trim G) i)
    unfold localBound;positivity
  · intro i _
    exact b _ (trim_positive G i) (degree_cap C k (trim G) x (mem_filter.mp hx).2 i)
  rw [prod_const,card_univ];exact pow_le_pow_right₀ hu v

theorem growth_upper [Nonempty C] (hq : 2 ≤ Fintype.card C) {u : ℝ} (hu : 1 ≤ u)
    (b : ∀ d : ℕ, 0 < d → d ≤ k*Fintype.card C →
      localBound (Fintype.card C) (k*Fintype.card C) d ≤ u) :
    B C k ≤ u := by
  refine csSup_le (Set.nonempty_Ici.image (rate C k)) ?_
  rintro _ ⟨n,hn,rfl⟩
  obtain ⟨W,J,f,g,f',g',A,a,e⟩ := maximum C k n
  have t := host_upper C k A hq hu b
  rw [a,e] at t
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have v : 0 < u := by linarith
  rw [formula,← exp_log v,exp_le_exp,neg_div,neg_neg,div_le_iff₀ p,mul_comm]
  simpa only [log_pow] using log_le_log (mpos C k n) t
end Palette
