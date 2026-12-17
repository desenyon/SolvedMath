import Charges
/-! Count the total allowance by charging every original row containing
the chosen element exactly once. -/
open Finset
namespace Frankl
noncomputable section
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {w : X → ℝ} {x : V}

def size (w : X → ℝ) : ℝ := ∑ i, w i
def freq (r : X → Finset V) (w : X → ℝ) (x : V) : ℝ :=
  ∑ i, if x ∈ r i then w i else 0

theorem score_freq (r : X → Finset V) (w : X → ℝ) (x : V) :
    score r w x = 2 * freq r w x - size w := by
  rw [score,freq,size,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold sign
  split <;> simp; ring

theorem freq_pos (m : Mass r w) (x : V) : 0 ≤ freq r w x := by
  apply sum_nonneg
  intro i _
  split
  · exact m.pos _
  exact le_rfl

theorem sum_upperAt (r : X → Finset V) (w : X → ℝ) (x : V) :
    ∑ i : Views r x, upperAt r w x i = freq r w x := by
  let f (i : X) : Views r x :=
    ⟨r i ∩ kept r x,mem_traces.mpr ⟨i,rfl⟩⟩
  rw [freq,← sum_fiberwise univ f (fun i => if x ∈ r i then w i else 0)]
  apply sum_congr rfl
  intro j _
  rw [upperAt,atRow,sum_filter]
  apply sum_congr rfl
  intro i _
  have h : f i = j ↔ (r i).erase x = j.val := by
    rw [← view r x i]
    exact Subtype.ext_iff
  have g : x ∉ j.val := missing j.property
  by_cases d : x ∈ r i
  · have a : r i = insert x j.val ↔ (r i).erase x = j.val :=
      ⟨fun e => by rw [e,erase_insert g], fun e => by rw [← e,insert_erase d]⟩
    simp [h,a,d]
  have a : r i ≠ insert x j.val := fun e => d (by rw [e];exact mem_insert_self _ _)
  simp [d,a]

theorem Least.arbitrary (b : Least r w) (hx : x ∈ ground r)
    {e : Views r x → ℝ} (h : Allowance (traceRow r (kept r x)) (massAt r w x) e) :
    ∃ y ∈ kept r x, size w ≤ 2 * freq r w y + ∑ i, e i := by
  have ne := b.still_live hx
  have s := erase_ssubset hx
  obtain ⟨p,c⟩ := b.law ne s
  have pos i : 0 ≤ massAt r w x i := sum_nonneg fun j _ => b.mass.pos j
  obtain ⟨y,hy,g⟩ := (h.transfer pos (b.table.project ne s.1) c).2
  rw [trace_ground s.1] at hy
  rw [show score (traceRow r (kept r x)) (massAt r w x) y = score r w y
      from push_score r w hy,score_freq] at g
  exact ⟨y,hy,by linarith only [g]⟩

theorem Least.transfer (b : Least r w) (hx : x ∈ ground r) :
    ∃ y ∈ kept r x, 2 * size w ≤ 4 * freq r w y + freq r w x := by
  obtain ⟨y,hy,h⟩ := b.arbitrary hx (b.rows.half_allowance x)
  simp only [div_eq_mul_inv,← sum_mul,sum_upperAt] at h
  exact ⟨y,hy,by linarith only [h]⟩
end
end Frankl
