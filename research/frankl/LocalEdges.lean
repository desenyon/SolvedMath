import CubeRate

/-! At a least failure, every coordinate needs many paired rows.
A coatom forces a positive additional cost. -/
open Finset
namespace Frankl.Cube
noncomputable section
open Twins
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V}
    {x : V} {w : X → ℝ} {a : ℝ}

def rebate (r : X → Finset V) (w : X → ℝ) (x : V) := atRow r w (kept r x)
def rebates (r : X → Finset V) (w : X → ℝ) := ∑ x ∈ ground r, rebate r w x

theorem top_view (t : Table r) (hx : x ∈ ground r) :
    ∃ i : Views r x, i.val = kept r x ∧ ∃ j, r j = insert x i.val := by
  obtain ⟨j,h⟩ := t.top
  have d : kept r x ∈ traces r (kept r x) :=
    mem_traces.mpr ⟨j,by rw [h,inter_eq_right.mpr (erase_subset _ _)]⟩
  exact ⟨⟨_,d⟩,rfl,j,by change r j = insert x (kept r x);rw [h,kept,insert_erase hx]⟩

theorem credit (b : Rows r w) (hx : x ∈ ground r) {z : V} (hz : z ∈ kept r x) :
    rebate r w x ≤ freq (P r x) (cheap r w x) z := by
  obtain ⟨i,e,u⟩ := top_view b.table hx
  let g (j : Views r x) := if z ∈ P r x j then cheap r w x j else 0
  have h : g i = rebate r w x := by
    have m : z ∈ P r x i := by change z ∈ i.val; rwa [e]
    unfold g
    rw [ite_eq_left m,b.cheap_of_upper i u,lowerAt,e]
    rfl
  rw [← h]
  apply single_le_sum (s := univ) (f := g) _ (mem_univ _)
  intro j _
  unfold g
  split
  · exact cheap_pos b.mass j
  exact le_rfl

theorem local_bound (b : Least r w) (c : Capped r w a) (hx : x ∈ ground r) :
    size w - 2*a + 2*rebate r w x ≤ paired r w x := by
  obtain ⟨q,h⟩ := (b.one_drop hx).1
  have t : Table (P r x) := b.proj_table hx
  obtain ⟨z,hz,e⟩ := h.toLaw.pick _ (h.safe _ (heavy_mass b.rows x)) t
  rw [ground_eq] at hz
  have l := c z (mem_erase.mp hz).2
  have k := split_score r w hz
  rw [score_freq r w,score_freq (P r x) (cheap r w x)] at k
  change _ ≤ size (cheap r w x)
  linarith only [e,l,k,credit b.rows hx hz]

theorem saved (b : Least r w) : 0 < rebates r w := by
  obtain ⟨x,l⟩ := b.table.lowest w
  obtain ⟨i,_,n,_,p,_⟩ := b.twins l.1
  have sub : r i ⊆ kept r x :=
    fun y h => mem_erase.mpr ⟨by rintro rfl;exact n h,row_sub r i h⟩
  have d := b.increasing sub (b.coatom l)
  rw [b.table.at_present] at d
  exact (p.trans_le d).trans_le (single_le_sum (f := rebate r w)
    (fun _ _ => atRow_nonneg b.mass _) l.1)

theorem needed (b : Least r w) (c : Capped r w a) :
    ((ground r).card:ℝ)*(size w - 2*a) + 2*rebates r w ≤ total r w := by
  have e := sum_le_sum (s := ground r) fun x hx => local_bound b c hx
  simpa only [rebates,total,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] using e
end
end Frankl.Cube
