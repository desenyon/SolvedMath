module
public import Extreme.Finite

@[expose] public section
noncomputable section
namespace Extreme
open Finset Weight

variable {n d : ℕ}

/-- Each term is given by an integer coefficient and a list of variable indices.
Repetitions in a term and multiple occurrences of the same term are allowed. -/
def Ordinary (n d : ℕ) (f : (Fin n → Bool) → Prop) (w : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (c : I → ℤ) (a : I → List (Fin n)),
    (∀ i, (a i).length ≤ d) ∧
    Gate f (fun x => ∑ i, (c i:ℝ) * ((a i).map (fun j => bit (x j))).prod) ∧
    (∑ i, (c i).natAbs) = w

def Universal (n r : ℕ) : Prop :=
  ∀ d f w, Ordinary n d f w → ∃ v ≤ r, Ordinary n d f v

theorem collapse (l : List (Fin n)) (x : Fin n → Bool) :
    (l.map (fun j => bit (x j))).prod = mon l.toFinset x := by
  induction l with
  | nil => simp [mon]
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,ih,List.toFinset_cons,mon]
    by_cases h : i ∈ l.toFinset
    · cases he : x i with
      | false =>
        have hz : bit (x i) = 0 := by simp [bit,he]
        rw [insert_eq_of_mem h,prod_eq_zero h hz,mul_zero]
      | true => simp [bit,insert_eq_of_mem h]
    · rw [prod_insert h]

theorem collect {f : (Fin n → Bool) → Prop} {w : ℕ} (h : Ordinary n d f w)
    {k : ℕ} (hk : min d n ≤ k) :
    ∃ c : Idx (Fin n) k → ℤ, Gate f (iev c) ∧ Total c ≤ w := by
  obtain ⟨I,hI,c,a,ha,hg,rfl⟩ := h
  let g (i : I) : Idx (Fin n) k := ⟨(a i).toFinset,(mem_mons _).mpr
    ((le_min ((a i).toFinset_card_le.trans (ha i))
      (by simpa using card_le_univ (a i).toFinset)).trans hk)⟩
  let b (j : Idx (Fin n) k) := ∑ i with g i = j, c i
  refine ⟨b,?_,?_⟩
  · intro x
    simp only [hg x,iev,eval_apply]
    rw [← sum_fiberwise univ g (fun i =>
      (c i:ℝ)*((a i).map (fun j => bit (x j))).prod)]
    apply iff_of_eq
    congr 1
    apply sum_congr rfl
    intro j _
    simp only [b,Int.cast_sum,sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [← (mem_filter.mp hi).2,collapse]
  · unfold Total b
    exact (sum_le_sum (fun j _ => Int.natAbs_sum_le _ _)).trans
      (sum_fiberwise univ g (fun i => (c i).natAbs)).le

theorem expand {f : (Fin n → Bool) → Prop} {c : Idx (Fin n) d → ℤ}
    (h : Gate f (iev c)) {k : ℕ} (hk : d ≤ k) : Ordinary n k f (Total c) := by
  refine ⟨Idx (Fin n) d,inferInstance,c,fun i => i.val.toList,?_,?_,rfl⟩
  · intro i
    rw [length_toList]
    exact ((mem_mons _).mp i.property).trans hk
  intro x
  simp only [collapse,toList_toFinset,h x,iev,eval_apply]

theorem exact_max (n r : ℕ) : W n ≤ r ↔ Universal n r := by
  constructor
  · intro hr d f w h
    obtain ⟨c,hc,_⟩ := collect h (k:=min d n) le_rfl
    obtain ⟨b,hb,hw⟩ := gate_spec (min d n) n f _ (iev_mem c) hc
    exact ⟨_,hw.trans ((gate_le (min_le_right d n)).trans hr),expand hb (min_le_left d n)⟩
  intro h
  apply Finset.sup_le
  intro d _
  apply gate_min
  intro f p hp hg
  obtain ⟨c,hc,_⟩ := gate_spec d n f p hp hg
  obtain ⟨v,hv,hr⟩ := h d f _ (expand hc le_rfl)
  obtain ⟨b,hb,hw⟩ := collect hr (min_le_left d n)
  exact ⟨b,hb,hw.trans hv⟩

end Extreme
