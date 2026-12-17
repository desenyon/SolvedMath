import Saving

/-! Consequences if the maximum frequency reaches no more than 3/7. -/
open Finset
namespace Frankl
noncomputable section
open scoped Classical
variable {V X : Type} [DecidableEq V] [Fintype X] {r : X → Finset V} {w : X → ℝ}
    {x y : V}

structure Boundary (r : X → Finset V) (w : X → ℝ) : Prop extends Least r w where
  cap : ∀ x ∈ ground r, 7 * freq r w x ≤ 3 * size w

structure ChoiceAt (r : X → Finset V) (w : X → ℝ) (x y : V) : Prop where
  head : x ∈ ground r
  other : y ∈ kept r x
  test : 0 ≤ score (lowerRow r x) (testWeight r w x) y

theorem Least.has_choice (b : Least r w) (hx : x ∈ ground r) :
    ∃ y, ChoiceAt r w x y := by
  obtain ⟨y,hy,e⟩ := b.lower_wins hx
  exact ⟨y,hx,hy,e⟩

theorem Boundary.regular (b : Boundary r w) (hx : x ∈ ground r) :
    7 * freq r w x = 3 * size w := by
  obtain ⟨y,hy,z,hz,d⟩ := b.switch_bound hx
  have py := b.cap y (mem_erase.mp hy).2
  have pz := b.cap z (mem_erase.mp hz).2
  linarith only [d,b.cap x hx,py,pz]

theorem Boundary.minimal (b : Boundary r w) (hx : x ∈ ground r) : Lowest r w x :=
  ⟨hx,fun y hy => by linarith only [b.regular hx,b.regular hy]⟩

theorem Boundary.no_gain (b : Boundary r w) (hx : x ∈ ground r) (hy : y ∈ kept r x) :
    score (lowerRow r x) (testWeight r w x) y + savings r w x y ≤ 0 := by
  obtain ⟨z,hz,d⟩ := b.gain hx hy
  linarith only [d,b.cap x hx,b.cap y (mem_erase.mp hy).2,b.cap z (mem_erase.mp hz).2]

theorem Boundary.fixed (b : Boundary r w) (h : ChoiceAt r w x y) :
    score (lowerRow r x) (testWeight r w x) y = 0 ∧ savings r w x y = 0 := by
  have a := b.no_gain h.head h.other
  have d := b.rows.savings_pos x y
  constructor <;> linarith only [h.test,a,d]

theorem Boundary.used (b : Boundary r w) (h : ChoiceAt r w x y) {i : Views r x}
    (hi : 0 < price r w x y i) : needs r w x y i := by
  by_contra n
  have q : refund r w x y i ≤ savings r w x y :=
    single_le_sum (f := refund r w x y)
      (fun j _ => (b.rows.refund_bounds y j).1) (mem_univ i)
  rw [(b.fixed h).2,refund,ite_eq_right n] at q
  exact hi.not_ge q

theorem Boundary.positive_coatom (b : Boundary r w) (hx : x ∈ ground r) :
    0 < atRow r w (kept r x) := by
  obtain ⟨i,_,dx,_,p,_⟩ := b.twins hx
  have l : r i ⊆ kept r x :=
    fun y hy => mem_erase.mpr ⟨by rintro rfl; exact dx hy,row_sub r i hy⟩
  have e := b.increasing l (b.coatom (b.minimal hx))
  rw [b.table.at_present] at e
  exact p.trans_le e

theorem Boundary.no_double (b : Boundary r w) (h : ChoiceAt r w x y) :
    ¬∃ i, r i = (kept r x).erase y := by
  rintro ⟨a,ha⟩
  have miss : x ∉ r a := by rw [ha]; simp [kept]
  let i : Views r x := ⟨r a,mem_traces.mpr ⟨a,by rw [view,erase_eq_of_notMem miss]⟩⟩
  have o : Original r x i := ⟨a,rfl⟩
  have e : i.val = (kept r x).erase y := ha
  have dy : y ∉ i.val := by rw [e];simp
  have xy : x ≠ y := (mem_erase.mp h.other).1.symm
  have z : insert x i.val = kept r y := by
    rw [e,kept,kept,erase_right_comm,insert_erase (mem_erase.mpr ⟨xy,h.head⟩)]
  have l : 0 < price r w x y i := by
    simp only [price,o,dy,not_false_eq_true,ite_true,upperAt,z]
    exact b.positive_coatom (mem_erase.mp h.other).2
  have k := b.used h l
  rw [needs,ite_eq_right dy] at k
  obtain ⟨j,s,d,f⟩ := k
  have sub : j.val ⊆ i.val := by
    intro v hv
    rw [e]
    exact mem_erase.mpr ⟨by rintro rfl;exact d hv,view_sub j hv⟩
  exact f.ne (congrArg (massAt r w x) (Subtype.ext (Subset.antisymm sub s)))
end
end Frankl
