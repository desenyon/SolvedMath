import BoardEleven

/-! Local consequences in implication form. Each negative premise
rules out one way to satisfy a required edge or path. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict.Order11
noncomputable section
namespace Board

def via (b : Board) (i j : ℕ) := ∃ v, b.r (b.x i) v ∧ b.r v (b.x j)
def gap (b : Board) (i j : ℕ) := b.x j ∈ neutral b.r (b.x i)

variable (b : Board)

theorem loop (i : ℕ) : b.arc i i → False := b.pack.oriented.loopless _
theorem diag (i : ℕ) : b.via i i → False :=
  fun ⟨_,p,q⟩ => b.pack.oriented.asymmetric p q
theorem anti (i j : ℕ) : b.arc i j → b.arc j i → False :=
  fun p q => b.pack.oriented.asymmetric p q
theorem tri (i j : ℕ) : b.via i j → b.arc j i → False :=
  fun ⟨_,p,q⟩ t => b.pack.free ⟨_,_,_,p,q,t⟩
theorem step (i k j : ℕ) : b.arc i k → b.arc k j → ¬b.via i j → False :=
  fun p q h => h ⟨_,p,q⟩
theorem miss1 (i j : ℕ) : b.gap i j → b.arc i j → False := fun h => (mem_neutral.mp h).2.1
theorem miss2 (i j : ℕ) : b.gap i j → b.arc j i → False := fun h => (mem_neutral.mp h).2.2
theorem missingSelf (i : ℕ) : b.gap i i → False := fun h => (mem_neutral.mp h).1 rfl
theorem path (i j : ℕ) (ok : decide (i < 11 ∧ j < 11 ∧ i ≠ j) = true) :
    ¬b.arc i j → ¬b.arc j i → ¬b.via i j → False := by
  obtain ⟨hi,hj,n⟩ := of_decide_eq_true ok
  exact fun ij ji h => h (b.pack.via (mem_neutral.mpr
    ⟨fun g => n (b.inj hi hj g.symm),ij,ji⟩))

def none11 (P : ℕ → Prop) :=
  ¬P 0 → ¬P 1 → ¬P 2 → ¬P 3 → ¬P 4 → ¬P 5 → ¬P 6 → ¬P 7 → ¬P 8 → ¬P 9 → ¬P 10 → False

theorem label (P : b.V → Prop) (h : ∃ v, P v) : none11 (fun j => P (b.x j)) := by
  obtain ⟨v,hv⟩ := h
  intro a c d e f g i j k l m
  rcases b.all v with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a hv
  · exact c hv
  · exact d hv
  · exact e hv
  · exact f hv
  · exact g hv
  · exact i hv
  · exact j hv
  · exact k hv
  · exact l hv
  exact m hv

theorem two (i j : ℕ) (h : b.via i j) :
    none11 (fun k => b.arc i k ∧ b.arc k j) :=
  b.label (fun v => b.r (b.x i) v ∧ b.r v (b.x j)) h

theorem square (i j : ℕ) (h : b.arc j i) :
    none11 (fun k => b.arc i k ∧ b.via k j) := by
  obtain ⟨v,_,w,_,p,q,t⟩ := b.pack.paths.sq _ (mem_univ _) _ (mem_univ _) h
  exact b.label (fun u => b.r (b.x i) u ∧ ∃ z, b.r u z ∧ b.r z (b.x j)) ⟨v,p,w,q,t⟩

def skip (j t : ℕ) (P : Prop) := if j == t then True else ¬P
def except (j : ℕ) (P : ℕ → Prop) :=
  skip j 0 (P 0) → skip j 1 (P 1) → skip j 2 (P 2) → skip j 3 (P 3) →
  skip j 4 (P 4) → skip j 5 (P 5) → skip j 6 (P 6) → skip j 7 (P 7) → skip j 8 (P 8) → skip j 9 (P 9) →
  skip j 10 (P 10) → False

theorem reject {P : b.V → Prop} {j t : ℕ} (s : skip j t (P (b.x t))) :
    ¬(P (b.x t) ∧ b.x t ≠ b.x j) := by
  rintro ⟨p,n⟩
  have e : j ≠ t := fun h => n (congrArg b.x h.symm)
  exact (show ¬P (b.x t) by simpa [skip,e] using s) p

theorem avoid (P : b.V → Prop) (j : ℕ) (h : ∃ v, P v ∧ v ≠ b.x j) :
    except j (fun t => P (b.x t)) := by
  intro a c d e f g i k l m n
  exact b.label (fun v => P v ∧ v ≠ b.x j) h
    (b.reject a) (b.reject c) (b.reject d) (b.reject e) (b.reject f)
    (b.reject g) (b.reject i) (b.reject k) (b.reject l) (b.reject m) (b.reject n)

theorem left (P Q : Prop) (h : P ∧ Q) (n : ¬P) : False := n h.1
theorem right (P Q : Prop) (h : P ∧ Q) (n : ¬Q) : False := n h.2


theorem dn (i j : ℕ) : except j (fun t => b.arc i t) :=
  b.avoid (fun v => b.r (b.x i) v) j (b.pack.through_thirteen (by rw [b.order];decide) _ _)

theorem up (i j : ℕ) : except j (fun t => b.arc t i) :=
  b.avoid (fun v => b.r v (b.x i)) j (b.pack.reverse.through_thirteen (by rw [b.order];decide) _ _)

theorem neutrals (i j : ℕ) : except j (fun t => b.gap i t) := by
  apply b.avoid (fun v => v ∈ neutral b.r (b.x i))
  by_contra! hn
  have sm : (neutral b.r (b.x i)).card ≤ 1 :=
    card_le_one.mpr fun v hv w hw => (hn v hv).trans (hn w hw).symm
  have := b.pack.two_neutrals (b.x i)
  omega

end Board

theorem Opt.pin (b : Opt) (j : ℕ) (ok : decide (0 < j ∧ j ≤ 4) = true) :
    ¬b.arc 0 j → False :=
  fun h => h (b.out j (of_decide_eq_true ok).1 (of_decide_eq_true ok).2)
end
end Triangle.Strict.Order11
