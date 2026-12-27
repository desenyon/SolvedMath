module
public import M.Cluster

@[expose] public section
noncomputable section
namespace Bases
open Finset Real Modulus

variable {D I : Type} [Fintype D] [Fintype I] [DecidableEq I]
  {V : I → D → ℂ} {b : I → Bool} {s : Finset I} {i : I} {p : ℕ}

structure Packet (V : I → D → ℂ) (b : I → Bool) (s : Finset I) : Prop where
  many : 2 ≤ s.card
  center : ∃ i ∈ s, Close V i s
  ordinary : ∀ j ∈ s, b j = false
  isolated : ClosedRows V b s
  light : ∀ j ∈ s, load V j ≤ cutoff

theorem light_of_total {d : I → ℝ} (hs : s.card < 10000)
    (ht : 0 < ∑ i ∈ s, d i)
    (hd : ∀ i ∈ s, d i ≤ 8)
    (hh : ∀ i ∈ s, cutoff ≤ load V i → d i ≤ -100000) :
    ∀ j ∈ s, load V j ≤ cutoff := by
  intro j hj
  by_contra! bad
  have he := hh j hj bad.le
  have b : (∑ i ∈ s.erase j, d i) ≤ ∑ _i ∈ s.erase j, (8:ℝ) :=
    sum_le_sum fun i hi => hd i (mem_of_mem_erase hi)
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hj] at b
  rw [←add_sum_erase _ _ hj] at ht
  have hk : ((s.card-1:ℕ):ℝ) ≤ 10000 := by exact_mod_cast (show s.card-1 ≤ 10000 by omega)
  linarith

theorem packet_of_deficit (hp : Good p) (hV : ∀ i, normalized (V i))
    {r : I → ℝ} (hr : ∀ i, 0 < r i) (hl : ∀ i, load V i ≤ 2*r i)
    (bad : (∑ i, lower (r i)) < score p V b) :
    ∃ s, Packet V b s := by
  let d := fun i => price p V b i - lower (r i)
  have ht : 0 < ∑ i, d i := by
    unfold d; rw [sum_sub_distrib]; exact sub_pos.mpr bad
  obtain ⟨T,hT,⟨i,hi,hdi⟩,hmin⟩ := localize ht V b
  have hw : ¬ ∀ j, i ≠ j → weak (b i) (b j) (overlap (V i) (V j)) :=
    fun h => (not_le.mpr (sub_pos.mp hdi)) (weak_bound hp hV h (hr i) (hl i))
  push Not at hw
  obtain ⟨j,hj,hij⟩ := hw
  have bi : b i = false := Bool.eq_false_iff.mpr (fun e => hij (Or.inl e))
  have hs : load V i < 1000 :=
    lt_of_not_ge fun g => (not_le.mpr (sub_pos.mp hdi))
      ((price_bound hp hV bi).trans (reserve_large (hr i) g (hl i)))
  obtain ⟨s,hst,his,hc,hk,hb,ha⟩ := grow hV hT hi bi hs
  have hjs : j ∈ s := by_contra fun e => hij (hc i his j e)
  have h2 : 2 ≤ s.card := by
    have hh := card_le_card (show ({i,j}:Finset I) ⊆ s from insert_subset his (singleton_subset_iff.mpr hjs))
    simpa [hj] using hh
  refine ⟨s,h2,⟨i,his,ha⟩,hb,hc,light_of_total hk (hmin s hst ⟨i,his⟩ hc) ?_ ?_⟩
  · intro k h
    unfold d
    linarith [price_bound hp hV (hb k h),reserve (hr k) (load_nn V k) (hl k)]
  intro k h hk'
  unfold d
  linarith [price_bound hp hV (hb k h),reserve_huge (hr k) hk' (hl k)]

theorem select_packet [DecidableEq D] [Nonempty I] (hp : Good p)
    (hV : ∀ i, normalized (V i)) (h : ∀ i, 0 < load V i)
    (bad : 2 * log (gram V).permanent.re < score p V b) :
    ∃ s, Packet V b s := by
  obtain ⟨_,hr,hl,he⟩ := estimate_rates hV h
  exact packet_of_deficit hp hV hr hl (he.trans_lt bad)

end Bases
