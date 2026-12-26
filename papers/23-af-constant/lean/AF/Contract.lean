module
public import AF.Positive

@[expose] public section
noncomputable section
namespace AF
open Finset Function Real Sum
variable {J : Type} [DecidableEq J]

abbrev Joint (J : Type) := (J ⊕ J → ℂ) → ℂ

def contract : List J → Joint J → Joint J
  | [], f => f
  | i::L, f => elim (inl i) (inr i) (contract L f)

def cost (a : ℝ) := a*log a + (1-a)*log (1-a)
def bill (p : J → ℝ) (z : J ⊕ J → ℝ) (i : J) :=
  p i*log (z (inl i)) + (1-p i)*log (z (inr i))

def capacity (p : J → ℝ) (s : Finset J) (K : ℝ) (f : Joint J) :=
  ∀ z : J ⊕ J → ℝ, (∀ i, 0 < z i) →
    exp (K + ∑ i ∈ s, bill p z i) ≤ (f (fun i => z i)).re

variable {s : Finset J} {p : J → ℝ} {K : ℝ} {f : Joint J}

theorem capacity_step (h : Good f) (hp : ∀ i, 0 < p i ∧ p i < 1)
    {i : J} (hi : i ∉ s) (hs : capacity p (insert i s) K f) :
    capacity p s (K + cost (p i)) (elim (inl i) (inr i) f) := by
  intro z hz
  have hpos : ∀ l, 0 ≤ z l := fun l => (hz l).le
  rw [show K + cost (p i) + ∑ j ∈ s, bill p z j =
    (K+∑ j ∈ s, bill p z j)+p i*log (p i)+(1-p i)*log (1-p i) by unfold cost; ring]
  apply elim_cost h (inl i) (inr i) z hpos (hp i).1 (sub_pos.mpr (hp i).2) (by ring)
  intro x y hx hy
  let w := update (update z (inl i) x) (inr i) y
  have hw : ∀ l, 0 < w l := by
    intro l
    unfold w
    by_cases e : l = inr i
    · simpa [e]
    rw [update_of_ne e]
    by_cases g : l=inl i
    · simpa [g]
    rw [update_of_ne g]
    exact hz l
  have he : (fun l => (w l:ℂ)) =
      update (update (fun l => (z l:ℂ)) (inl i) x) (inr i) y := by
    funext l
    cases l with
    | inl j => by_cases e : j=i <;> simp [w,e]
    | inr j => by_cases e : j=i <;> simp [w,e]
  have hb : ∑ j ∈ s, bill p w j = ∑ j ∈ s, bill p z j := by
    apply sum_congr rfl
    intro j hj
    have hn : j ≠ i := by rintro rfl; contradiction
    simp [bill,w,hn]
  have he' : bill p w i = p i*log x + (1-p i)*log y := by simp [bill,w]
  have hh := hs w hw
  rw [sum_insert hi,hb,he',he] at hh
  unfold pin
  apply le_trans _ hh
  exact le_of_eq (by ring_nf)

theorem good_step [Fintype J] {i : J} (h : Good f)
    (hs : capacity p s K (elim (inl i) (inr i) f)) :
    Good (elim (inl i) (inr i) f) := by
  refine ⟨continuous_elim h.cont _ _,h.lin.elim _ _,?_,elim_pos h _ _⟩
  rcases elim_stable h.lin h.stable (inl i) (inr i) with ht|ht
  · exact ht
  have hh := hs (fun _ => 1) (fun _ => zero_lt_one)
  rw [ht,Complex.zero_re] at hh
  exact False.elim ((exp_pos _).not_ge hh)

theorem cost_induction [Fintype J] (h : Good f) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (L : List J) (hn : L.Nodup) (hd : Disjoint L.toFinset s)
    (hs : capacity p (L.toFinset ∪ s) K f) :
    Good (contract L f) ∧ capacity p s
      (K + ∑ i ∈ L.toFinset, cost (p i)) (contract L f) := by
  induction L generalizing s with
  | nil => exact ⟨h,by simpa [contract] using hs⟩
  | cons i L ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    have hi' : i ∉ L.toFinset := by simpa
    have hi'' : i ∉ s := disjoint_left.mp hd (by simp)
    have hg : Disjoint L.toFinset (insert i s) := by
      apply disjoint_left.mpr
      intro j hj he
      rcases mem_insert.mp he with rfl|he
      · contradiction
      exact disjoint_left.mp hd (by simp [hj]) he
    rw [List.toFinset_cons,insert_union,← union_insert] at hs
    obtain ⟨ha,hb⟩ := ih hn hg hs
    have hc := capacity_step ha hp hi'' hb
    refine ⟨good_step ha hc,?_⟩
    rw [List.toFinset_cons,sum_insert hi',add_comm (cost (p i)),← add_assoc]
    exact hc

theorem capacity_bound [Fintype J] (h : Good f) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hs : capacity p univ K f) :
    exp (K + ∑ i, cost (p i)) ≤ (contract univ.toList f (fun _ => 1)).re := by
  have hh := (cost_induction (s:=∅) (K:=K) h hp univ.toList (nodup_toList _)
    (by simp) (by simpa)).2 (fun _ => 1) (fun _ => zero_lt_one)
  simpa using hh
