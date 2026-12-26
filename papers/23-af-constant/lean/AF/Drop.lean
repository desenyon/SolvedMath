module
public import AF.Reduce

@[expose] public section
noncomputable section
namespace AF
open Matrix Finset Real
open scoped ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Sq I} {U V : Sq I}

def Upper (I : Type) [Fintype I] [DecidableEq I] :=
  ∀ A : I → Sq I, (∀ i, (A i).PosDef) → (∀ i, tr (A i) = 1) →
    ∃ r : ℝ, disc A = r ∧ 0 < r ∧ r ≤ exp (∑ i, charge (A i))

theorem drop_bound (h : ∀ i, (A i).PosDef) (ht : ∀ i, tr (A i) = 1)
    (hu : Orth U) (i j : I) (ih : Upper (Gone i)) :
    ∃ r : ℝ, slot A i (proj (U.col j)) = r ∧ 0 < r ∧
      r ≤ exp ((∑ l, charge (A l)) - charge (A i) -
        7/8 * (ev U j (∑ l, A l) - ev U j (A i))) := by
  obtain ⟨V,hv,he⟩ := hu.rebase j i
  let B := fun l : Gone i => shrink V i (A l)
  have hb (l : Gone i) : (B l).PosDef := shrink_pos (h l) hv i
  have hm (l : Gone i) : (normal (B l)).PosDef := by
    let _ : Nonempty (Gone i) := ⟨l⟩
    exact normal_pos (hb l)
  have hm' (l : Gone i) : tr (normal (B l)) = 1 := by
    let _ : Nonempty (Gone i) := ⟨l⟩
    exact normal_trace (hb l)
  obtain ⟨r,hr,hr₀,hr₁⟩ := ih _ hm hm'
  have hpos (l : Gone i) : 0 < tr (B l) := by
    let _ : Nonempty (Gone i) := ⟨l⟩
    exact tr_pos (hb l)
  have hp := prod_pos (s:=univ) (fun l _ => hpos l)
  refine ⟨(∏ l, tr (B l))*r,?_,mul_pos hp hr₀,?_⟩
  · rw [← he,slot_proj A i hv,Complex.ofReal_mul,← hr]
    exact disc_normalize hb
  have hc : ∀ l : Gone i, tr (B l)*exp (charge (normal (B l))) ≤
      exp (charge (A l) - 7/8 * ev U j (A l)) := by
    intro l
    let _ : Nonempty (Gone i) := ⟨l⟩
    rw [← ev_eq (A l) he]
    exact compression_cost (h l) (ht l) hv i
  apply (mul_le_mul_of_nonneg_left hr₁ hp.le).trans
  rw [exp_sum,← prod_mul_distrib]
  apply (prod_le_prod₀ (fun l _ => mul_nonneg (hpos l).le (exp_pos _).le)
    (fun l _ => hc l)).trans
  rw [← exp_sum,sum_sub_distrib,← Finset.mul_sum,ev_sum]
  rw [remove_sum (fun l => charge (A l)),remove_sum (fun l => ev U j (A l))]

theorem select_slot [Nonempty I] (h : ∀ i, (A i).PosDef)
    (ht : ∀ i, tr (A i) = 1) :
    ∃ (i : I) (U : Sq I) (a : I → ℝ), Orth U ∧ (∀ j, 0 < a j) ∧ A i = herm U a ∧
      (∑ j, a j * exp (-(7/8)*(ev U j (∑ l, A l) - a j))) ≤ exp (charge (A i)) := by
  choose W b hw hb he using fun i => spectral_pos (h i)
  have hn (i) : ∑ j, b i j = 1 := by rw [← herm_trace (hw i),← he,ht]
  let s := fun i j => ev (W i) j (∑ l, A l)
  have hl (i j) : b i j ≤ s i j := by
    unfold s; rw [ev_sum]
    apply le_trans _ (single_le_sum
      (fun l _ => (ev_pos (h l) (hw i) j).le) (mem_univ i))
    rw [he i,ev_own (hw i)]
  obtain ⟨i,hi⟩ := select_row b s (fun i j => (hb i j).le) hn
    (fun i j => ev_pos (pos_total h) (hw i) j) hl
    (inverse_total h hw (fun i j => (hb i j).le) he)
  refine ⟨i,W i,b i,hw i,hb i,he i,?_⟩
  have hg : charge (A i) = -impurity (b i)/16 := by
    rw [charge,he i,herm_purity (hw i),impurity]
    ring
  rw [hg]; exact hi
