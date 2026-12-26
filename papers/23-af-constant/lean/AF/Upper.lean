module
public import AF.Drop

@[expose] public section
noncomputable section
namespace AF
open Matrix Finset Real
open scoped ComplexOrder

theorem upper_step {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (ih : ∀ i : I, Upper (Gone i)) : Upper I := by
  intro A h ht
  obtain ⟨i,U,a,hu,ha,he,hs⟩ := select_slot h ht
  choose r hr hr' hm using fun j => drop_bound h ht hu i j (ih i)
  refine ⟨∑ j, a j*r j,?_,?_,?_⟩
  · rw [← slot_self A i,he,herm,rep_sum,map_sum,Complex.ofReal_sum]
    apply sum_congr rfl
    intro j _
    rw [map_smul,hr,Complex.ofReal_mul,smul_eq_mul]
  · exact sum_pos (fun j _ => mul_pos (ha j) (hr' j)) univ_nonempty
  let C := (∑ l, charge (A l)) - charge (A i)
  have hh (j) : a j * r j ≤
      a j * exp (-(7/8)*(ev U j (∑ l, A l) - a j)) * exp C := by
    apply (mul_le_mul_of_nonneg_left (hm j) (ha j).le).trans
    have hh : ev U j (A i) = a j := by rw [he,ev_own hu]
    rw [hh,mul_assoc,← exp_add]
    unfold C
    exact le_of_eq (by ring_nf)
  apply (sum_le_sum (s:=univ) (fun j _ => hh j)).trans
  rw [← Finset.sum_mul]
  apply (mul_le_mul_of_nonneg_right hs (exp_pos C).le).trans
  rw [← exp_add,show charge (A i)+C=∑ l, charge (A l) by unfold C; ring]

theorem upper (I : Type) [Fintype I] [DecidableEq I] : Upper I := by
  cases isEmpty_or_nonempty I with
  | inl h =>
    intro A _ _
    exact ⟨1,by simp [disc,signR],by norm_num,by simp⟩
  | inr h =>
    apply upper_step
    intro i
    exact upper (Gone i)
termination_by Fintype.card I
decreasing_by
  exact Fintype.card_subtype_lt (p:=fun j => j ≠ i) (x:=i) (by simp)

variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Sq I}

theorem positive_disc (h : ∀ i, (A i).PosDef) :
    ∃ r : ℝ, 0 < r ∧ disc A = r := by
  have hn (i) : (normal (A i)).PosDef := by
    let _ : Nonempty I := ⟨i⟩
    exact normal_pos (h i)
  have ht (i) : tr (normal (A i)) = 1 := by
    let _ : Nonempty I := ⟨i⟩
    exact normal_trace (h i)
  obtain ⟨r,hr,hp,_⟩ := upper I _ hn ht
  have hq (i) : 0 < tr (A i) := by
    let _ : Nonempty I := ⟨i⟩
    exact tr_pos (h i)
  refine ⟨(∏ i, tr (A i))*r,mul_pos (prod_pos fun i _ => hq i) hp,?_⟩
  rw [disc_normalize h,hr,Complex.ofReal_mul]
