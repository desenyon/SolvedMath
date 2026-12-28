module
public import J.Witness

@[expose] public section
noncomputable section
namespace Web
open Finset Real

variable {p q r : ℕ}

def triangle (D : Fin p → Fin p → ℝ) :=
  ∏ i, ∏ j ∈ univ.filter (i < ·), D i j

theorem triangle_pos {D : Fin p → Fin p → ℝ} (hd : ∀ i j, 0 < D i j) :
    0 < triangle D := prod_pos fun i _ => prod_pos fun j _ => hd i j

theorem triangle_log {D : Fin p → Fin p → ℝ} (hd : ∀ i j, 0 < D i j)
    (hs : ∀ i j, D i j = D j i) :
    log (triangle D) = (∑ i, ∑ j, log (D i j))/2 - (∑ i, log (D i i))/2 := by
  let w := fun i j => if i < j then log (D i j) else 0
  have ht : log (triangle D) = ∑ i, ∑ j, w i j := by
    rw [triangle,log_prod (fun i _ => (prod_pos fun j _ => hd i j).ne')]
    apply sum_congr rfl
    intro i _
    rw [log_prod (fun j _ => (hd i j).ne'),sum_filter]
  have he (i j) : log (D i j) = w i j + w j i + if i = j then log (D i j) else 0 := by
    rcases lt_trichotomy i j with h|h|h
    · simp [w,h,not_lt.mpr h.le,h.ne]
    · subst j; simp [w]
    · simp [w,h,not_lt.mpr h.le,h.ne',hs i j]
  have hh : (∑ i, ∑ j, log (D i j)) =
      (∑ i, ∑ j, (w i j + w j i + if i = j then log (D i j) else 0)) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => he i j
  simp only [sum_add_distrib,Fintype.sum_ite_eq] at hh
  have ec : (∑ i, ∑ j, w j i) = ∑ j, ∑ i, w j i := sum_comm
  rw [ec] at hh
  linarith

def restricted (r : ℕ) (P : Mat (Ix p q)) (i j : Fin p) :=
  if j ∈ row r i then P (.inl i) (.inl j) else 1

def quotient (r : ℕ) (P : Mat (Ix p q)) :=
  (triangle (restricted r P) * triangle (fun i j => P (.inr i) (.inr j)) *
    (∏ i, P (.inr i) (.inr i))^(r+1)) / ∏ i, ∏ j, P (.inl i) (.inr j)

theorem quotient_log {P : Mat (Ix p q)} (h : Lorentz P) (r : ℕ) :
    0 < quotient r P ∧ log (quotient r P) = web r P := by
  have hs (i j) : P i j = P j i := by simpa using (h.2.choose.apply j i)
  have ha (i j) : 0 < restricted r P i j := by unfold restricted; split; exact h.1 _ _; norm_num
  have hf (i j) : restricted r P i j = restricted r P j i := by
    simp [restricted,row,and_comm,hs (.inl i) (.inl j)]
  have he : log (triangle (restricted r P)) =
      (∑ i, ∑ j ∈ row r i, log (P (.inl i) (.inl j)))/2 := by
    have hh (i : Fin p) : (∑ j, log (restricted r P i j)) =
        ∑ j ∈ row r i, log (P (.inl i) (.inl j)) := by
      simp [restricted,row,sum_filter,apply_ite log]
    have hd (i : Fin p) : restricted r P i i = 1 := by simp [restricted,row,offset]
    simp only [triangle_log ha hf,hh,hd,log_one,sum_const_zero,zero_div,sub_zero]
  have h1 := triangle_pos ha
  have h2 := triangle_pos (fun i j => h.1 (.inr i) (.inr j))
  have h3 : 0 < ∏ i, P (.inr i) (.inr i) := prod_pos fun i _ => h.1 _ _
  have h4 : 0 < ∏ i, ∏ j, P (.inl i) (.inr j) := prod_pos fun i _ => prod_pos fun j _ => h.1 _ _
  unfold quotient
  refine ⟨div_pos (mul_pos (mul_pos h1 h2) (pow_pos h3 _)) h4, ?_⟩
  rw [log_div (mul_pos (mul_pos h1 h2) (pow_pos h3 _)).ne' h4.ne',
    log_mul (mul_pos h1 h2).ne' (pow_pos h3 _).ne',log_mul h1.ne' h2.ne',he,
    triangle_log (fun i j => h.1 (.inr i) (.inr j)) (fun i j => hs _ _),log_pow,
    log_prod (fun i _ => (h.1 (.inr i) (.inr i)).ne'),
    log_prod (fun i _ => (prod_pos fun j _ => h.1 (.inl i) (.inr j)).ne')]
  have hh (i : Fin p) : log (∏ j, P (.inl i) (.inr j)) =
      ∑ j, log (P (.inl i) (.inr j)) := log_prod (fun _ _ => (h.1 _ _).ne')
  simp_rw [hh]
  unfold web
  push_cast
  ring
