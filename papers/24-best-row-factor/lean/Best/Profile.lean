module
public import Best.Charge

@[expose] public section
noncomputable section
namespace Best
open Equiv Real Finset
variable {n k m : ℕ}

def Pad (a : Fin k → ℝ) (b : Fin n → ℝ) : Prop :=
  ∃ f : Fin k ↪ Fin n, (∀ t, b (f t) = a t) ∧ ∀ j, b j ≠ 0 → ∃ t, f t = j

theorem pad_self (a : Fin k → ℝ) : Pad a a :=
  ⟨Function.Embedding.refl _,fun _ => rfl,fun j _ => ⟨j,rfl⟩⟩

theorem pad_sum {a : Fin k → ℝ} {b : Fin n → ℝ} (h : Pad a b) :
    ∑ i, a i = ∑ j, b j := by
  obtain ⟨f,hf,hp⟩ := h
  have he : ∑ j ∈ univ.image f, b j = ∑ j, b j := by
    refine sum_subset (subset_univ _) ?_
    intro j _ hn; by_contra hh
    obtain ⟨i,hi⟩ := hp j hh
    exact hn (mem_image.mpr ⟨i,mem_univ _,hi⟩)
  rw [←he,sum_image f.injective.injOn]
  exact sum_congr rfl fun i _ => (hf i).symm

theorem pad_trans {a : Fin k → ℝ} {b : Fin n → ℝ} {d : Fin m → ℝ}
    (h : Pad a b) (g : Pad b d) : Pad a d := by
  obtain ⟨f,hf,hp⟩ := h
  obtain ⟨u,hu,hq⟩ := g
  refine ⟨f.trans u,fun i => (hu _).trans (hf i),?_⟩
  intro j hj
  obtain ⟨l,rfl⟩ := hq j hj
  obtain ⟨i,rfl⟩ := hp l (by rwa [← hu])
  exact ⟨i,rfl⟩

theorem pad_cancel {a : Fin k → ℝ} {b : Fin n → ℝ} {d : Fin m → ℝ}
    (ha : ∀ t, 0 < a t) (g : Pad b d) (h : Pad a d) : Pad a b := by
  obtain ⟨f,hf,hp⟩ := h
  obtain ⟨u,hu,hq⟩ := g
  choose l hl using fun i => hq (f i) (by rw [hf]; exact (ha i).ne')
  have hi : Function.Injective l := by
    intro i j he
    apply f.injective
    rw [←hl,←hl,he]
  refine ⟨⟨l,hi⟩,fun i => ?_,?_⟩
  · change b (l i) = _
    rw [←hu,hl,hf]
  · intro j hj
    obtain ⟨i,he⟩ := hp (u j) (by rwa [hu])
    exact ⟨i,u.injective ((hl i).trans he)⟩

abbrev Factor := (n : ℕ) → (Fin n → ℝ) → ℝ

def Valid (N : Factor) : Prop :=
  (∀ n b, (∀ i, 0 ≤ b i) → 0 ≤ N n b) ∧
  (∀ {r s} {b : Fin r → ℝ} {d : Fin s → ℝ}, (∀ i, 0 ≤ b i) → Pad b d → N r b = N s d) ∧
    ∀ n (A : Mat n), (∀ i j, 0 ≤ A i j) → perm A ≤ ∏ i, N n (A i)

open scoped Classical in
def special (a : Fin k → ℝ) (z : ℝ) : Factor :=
  fun _ b => if Pad a b then exp z else ∑ j, b j

theorem special_pad {a : Fin k → ℝ} (ha : ∀ t, 0 < a t) (z : ℝ)
    {b : Fin n → ℝ} {d : Fin m → ℝ} (h : Pad b d) :
    special a z n b = special a z m d := by
  classical
  have e : Pad a b ↔ Pad a d := ⟨fun g => pad_trans g h,pad_cancel ha h⟩
  simp [special,e,pad_sum h]

theorem special_nn (a : Fin k → ℝ) (z : ℝ) (b : Fin n → ℝ) (h : ∀ i, 0 ≤ b i) :
    0 ≤ special a z n b := by
  unfold special
  split
  · exact (exp_pos _).le
  · exact sum_nonneg fun i _ => h i

theorem special_self (a : Fin k → ℝ) (z : ℝ) : special a z k a = exp z := by
  simp [special,pad_self]

theorem make_table (a x : Fin k → ℝ) (ha : ∀ t, 0 < a t)
    (A : Mat n) (hn : ∀ i j, 0 ≤ A i j) :
    ∃ D : Table a x n, D.A = A ∧ ∀ i, i ∈ D.M ↔ Pad a (A i) := by
  classical
  have chooseSlot (i : Fin n) : ∃ f : Fin k → Fin n, Pad a (A i) →
      Function.Injective f ∧ (∀ t, A i (f t) = a t) ∧ ∀ j, 0 < A i j → ∃ t, f t = j := by
    by_cases h : Pad a (A i)
    · obtain ⟨f,hf,hp⟩ := h
      exact ⟨f,fun _ => ⟨f.injective,hf,fun j hj => hp j hj.ne'⟩⟩
    · exact ⟨fun _ => i,fun hs => (h hs).elim⟩
  choose f hf using chooseSlot
  let B : Mat n := fun i j => if Pad a (A i) then
    ∑ t : Fin k, if f i t = j then exp (x t) else 0 else A i j
  let M := univ.filter fun i => Pad a (A i)
  have hm (i : Fin n) : i ∈ M ↔ Pad a (A i) := by simp [M]
  refine ⟨⟨A,M,f,B,ha,hn,fun i hi => (hf i ((hm i).mp hi)).1,
    fun i hi => (hf i ((hm i).mp hi)).2.1,fun i hi => (hf i ((hm i).mp hi)).2.2,
    ?_,?_,?_⟩,rfl,hm⟩
  · intro i hi t
    have hp := (hm i).mp hi
    have hfi := (hf i hp).1
    simp [B,hp,hfi.eq_iff]
  · intro i hi j hj
    have hp := (hm i).mp hi
    have hh (t : Fin k) : f i t ≠ j := by
      intro e; have he := (hf i hp).2.1 t
      rw [e,hj] at he
      exact (ha t).ne he
    simp [B,hp,hh]
  · intro i hi
    have hp := (hm i).not.mp hi
    funext j; simp [B,hp]

end Best
