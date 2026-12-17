import Anchor

/-! Local consequences in implication form. Each negative premise
rules out one way to satisfy a required edge or path. -/
open Finset OAI.SeymourSecondNeighborhood
namespace Triangle.Strict.Nine
noncomputable section
namespace Board

def arc (b : Board) (i j : ℕ) := b.r (b.x i) (b.x j)
def via (b : Board) (i j : ℕ) := ∃ v, b.r (b.x i) v ∧ b.r v (b.x j)
def blank (b : Board) (i j : ℕ) := ¬b.arc i j ∧ ¬b.arc j i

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
theorem miss1 (i j : ℕ) : b.blank i j → b.arc i j → False := fun h => h.1
theorem miss2 (i j : ℕ) : b.blank i j → b.arc j i → False := fun h => h.2
theorem path (i j : ℕ) (ok : decide (i < 9 ∧ j < 9 ∧ i ≠ j) = true) :
    ¬b.arc i j → ¬b.arc j i → ¬b.via i j → False := by
  obtain ⟨hi,hj,n⟩ := of_decide_eq_true ok
  exact fun ij ji h => h (b.pack.via (mem_neutral.mpr
    ⟨fun g => n (b.inj hi hj g.symm),ij,ji⟩))

def none9 (P : ℕ → Prop) :=
  ¬P 0 → ¬P 1 → ¬P 2 → ¬P 3 → ¬P 4 → ¬P 5 → ¬P 6 → ¬P 7 → ¬P 8 → False

theorem label (P : b.V → Prop) (h : ∃ v, P v) : none9 (fun j => P (b.x j)) := by
  obtain ⟨v,hv⟩ := h
  intro a c d e f g i j k
  rcases b.all v with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a hv
  · exact c hv
  · exact d hv
  · exact e hv
  · exact f hv
  · exact g hv
  · exact i hv
  · exact j hv
  exact k hv

theorem two (i j : ℕ) (h : b.via i j) :
    none9 (fun k => b.arc i k ∧ b.arc k j) :=
  b.label (fun v => b.r (b.x i) v ∧ b.r v (b.x j)) h

theorem square (i j : ℕ) (h : b.arc j i) :
    none9 (fun k => b.arc i k ∧ b.via k j) := by
  obtain ⟨v,_,w,_,p,q,t⟩ := b.pack.paths.sq _ (mem_univ _) _ (mem_univ _) h
  exact b.label (fun u => b.r (b.x i) u ∧ ∃ z, b.r u z ∧ b.r z (b.x j)) ⟨v,p,w,q,t⟩

def skip (j t : ℕ) (P : Prop) := if j == t then True else ¬P
def except (j : ℕ) (P : ℕ → Prop) :=
  skip j 0 (P 0) → skip j 1 (P 1) → skip j 2 (P 2) → skip j 3 (P 3) →
  skip j 4 (P 4) → skip j 5 (P 5) → skip j 6 (P 6) → skip j 7 (P 7) → skip j 8 (P 8) → False

theorem reject {P : b.V → Prop} {j t : ℕ} (s : skip j t (P (b.x t))) :
    ¬(P (b.x t) ∧ b.x t ≠ b.x j) := by
  rintro ⟨p,n⟩
  have e : j ≠ t := fun h => n (congrArg b.x h.symm)
  exact (show ¬P (b.x t) by simpa [skip,e] using s) p

theorem avoid (P : b.V → Prop) (j : ℕ) (h : ∃ v, P v ∧ v ≠ b.x j) :
    except j (fun t => P (b.x t)) := by
  intro a c d e f g i k l
  exact b.label (fun v => P v ∧ v ≠ b.x j) h
    (b.reject a) (b.reject c) (b.reject d) (b.reject e) (b.reject f)
    (b.reject g) (b.reject i) (b.reject k) (b.reject l)

theorem dn (i j : ℕ) : except j (fun t => b.arc i t) :=
  b.avoid (fun v => b.r (b.x i) v) j (b.pack.branches b.order.le _ _)

theorem up (i j : ℕ) : except j (fun t => b.arc t i) :=
  b.avoid (fun v => b.r v (b.x i)) j (b.pack.reverse.branches b.order.le _ _)

theorem neutrals (i j : ℕ) : except j (fun t => b.blank i t) := by
  apply b.avoid (fun v => ¬b.r (b.x i) v ∧ ¬b.r v (b.x i))
  by_contra! hn
  have sm : (neutral b.r (b.x i)).card ≤ 1 := by
    apply card_le_one.mpr
    intro v hv w hw
    exact (hn v (mem_neutral.mp hv).2).trans (hn w (mem_neutral.mp hw).2).symm
  have := b.pack.two_neutrals (b.x i)
  omega

end Board
end
end Triangle.Strict.Nine
