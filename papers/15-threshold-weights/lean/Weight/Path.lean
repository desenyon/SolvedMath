module

public import Weight.Transfer

@[expose] public section
noncomputable section
namespace Weight
open Finset
variable {G : Type} [DecidableEq G] {k : G → ℕ} {d : ℕ}

def Valid (d : ℕ) (p : Mode k) := Simple p ∧ (groups p).card = d

def Good (d : ℕ) (l : List (Mode k)) : Prop :=
  (∀ p ∈ l, Valid d p) ∧
  l.Pairwise (fun p u => ¬ Below u p) ∧
  ∀ a p t b, l = a ++ p :: t :: b →
    Disjoint (groups p) (groups t) ∧
    ∀ u ∈ b, groups u ⊆ groups p ∪ groups t →
      groups u = groups p ∨ groups u = groups t

theorem Good.tail {p : Mode k} {l : List (Mode k)} (h : Good d (p::l)) : Good d l := by
  refine ⟨fun u hu => h.1 u (List.mem_cons_of_mem _ hu), (List.pairwise_cons.mp h.2.1).2,?_⟩
  intro a u t b he
  exact h.2.2 (p::a) u t b (by rw [he]; rfl)

theorem Good.front {p : Mode k} {l : List (Mode k)} (h : Good d (p::l)) :
    Valid d p := h.1 p List.mem_cons_self

theorem Good.later {p u : Mode k} {l : List (Mode k)} (h : Good d (p::l)) (hu : u ∈ l) :
    ¬Below u p := (List.pairwise_cons.mp h.2.1).1 u hu

theorem Good.ne {p u : Mode k} {l : List (Mode k)} (h : Good d (p::l)) (hu : u ∈ l) :
    p ≠ u := by
  rintro rfl
  exact h.later hu ⟨rfl,fun _ _ => Subset.rfl⟩

theorem Good.hide {p t u : Mode k} {l : List (Mode k)} (h : Good d (p::t::l))
    (hu : u ∈ l) (e : G → Bool) : tensor u (test p t e) = 0 := by
  by_contra hn
  obtain ⟨hd,hm⟩ := h.2.2 [] p t l rfl
  obtain ⟨hs,hp,ht⟩ := visible hd hn
  rcases hm u hu hs with he|he
  · exact h.later (List.mem_cons_of_mem _ hu) (hp he)
  · exact h.tail.later hu (ht he)

def gain (d : ℕ) (p : Mode k) : ℝ := volume p / ((2:ℝ)^d * pivot p)

theorem gain_pos (d : ℕ) (p : Mode k) : 0 < gain d p := by unfold gain volume pivot; positivity

variable [Fintype G]

theorem transfer_bound (p t : Mode k) (f : (Slot k → Bool) → ℝ) (a : ℝ)
    (hc : (groups p).card = d)
    (hf : transfer p t f = a * ((2:ℝ) ^ (Fintype.card G - (groups p).card) * volume p)) :
    ∃ e, (|a| * pivot p) * gain d p ≤ |f (test p t e)| := by
  obtain ⟨e,he⟩ := pick_probe (fun e => f (test p t e)) (weight p) (weight_abs p)
  refine ⟨e,?_⟩
  change |transfer p t f| ≤ _ at he
  have hb : (groups p).card ≤ Fintype.card G := card_le_univ _
  rw [hf, abs_mul, abs_of_pos (by unfold volume; positivity : 0 < (2:ℝ) ^ (Fintype.card G - (groups p).card) * volume p),
      Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] at he
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^Fintype.card G)
  refine le_trans (le_of_eq ?_) he
  have hp : pivot p ≠ 0 := by unfold pivot; positivity
  unfold gain
  rw [← hc]
  have ht : (2:ℝ) ^ Fintype.card G = 2 ^ (Fintype.card G - (groups p).card) * 2 ^ (groups p).card := by
    rw [← pow_add, Nat.sub_add_cancel hb]
  conv_lhs => lhs; rw [ht]
  field_simp

end Weight
