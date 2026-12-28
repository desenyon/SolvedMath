module
public import J.Margin
public import J.Rim

@[expose] public section
noncomputable section
namespace Web
open Finset Real Matrix

variable {p q r m : ℕ}

abbrev Ix (p q : ℕ) := Fin p ⊕ Fin q

def web (r : ℕ) (P : Mat (Ix p q)) :=
  (∑ i : Fin p, ∑ j ∈ row r i, log (P (.inl i) (.inl j)))/2 +
  (∑ i : Fin q, ∑ j : Fin q, log (P (.inr i) (.inr j)))/2 +
  ((r:ℝ)+1/2)*(∑ i : Fin q, log (P (.inr i) (.inr i))) -
  (∑ i : Fin p, ∑ j : Fin q, log (P (.inl i) (.inr j)))

def points (p : ℕ) (e : Fin q ≃ Cluster m) : Ix p q → V := Sum.elim rim (bead ∘ e)

theorem points_ball (p : ℕ) (e : Fin q ≃ Cluster m) (i : Ix p q) :
    dot (points p e i) (points p e i) < 1 := by
  cases i with
  | inl i => change dot (rim i) (rim i) < 1; rw [rim_norm]; norm_num [a]
  | inr i => exact bead_norm (e i)

theorem calc_web (e : Fin q ≃ Cluster m) :
    web r (gram (points p e)) =
    (∑ i : Fin p, ∑ j ∈ row r i, log (1-dot (rim i) (rim j)))/2 +
    (∑ i : Cluster m, ∑ j : Cluster m, log (1-dot (bead i) (bead j)))/2 +
    ((r:ℝ)+1/2)*(∑ i : Cluster m, log (1-dot (bead i) (bead i))) -
    (∑ i : Fin p, ∑ j : Cluster m, log (1-dot (rim i) (bead j))) := by
  simp only [web,gram,of_apply,points,Sum.elim_inl,Sum.elim_inr,Function.comp_apply]
  have he (x : V) : (∑ j, log (1-dot x (bead (e j)))) =
      ∑ j : Cluster m, log (1-dot x (bead j)) :=
    e.sum_comp (fun j => log (1-dot x (bead j)))
  simp_rw [he]
  rw [e.sum_comp (fun i => ∑ j : Cluster m, log (1-dot (bead i) (bead j))),
    e.sum_comp (fun i => log (1-dot (bead i) (bead i)))]

theorem witness (hp : p = q+2*r+1) (hsize : 10^13 ≤ p)
    (hq : q = 8*m+1) (hn : 8*(m:ℝ) = 0.5002*p) (hr : (r:ℝ)+1 = 0.2499*p) :
    ∃ P : Mat (Ix p q), Lorentz P ∧ P.rank ≤ 3 ∧ c*q*((r:ℝ)+1) < web r P := by
  subst q
  let e : Fin (8*m+1) ≃ Cluster m := Fintype.equivOfCardEq (by simp [Cluster];omega)
  have h : (10:ℝ)^13 ≤ p := by exact_mod_cast hsize
  have h0 : 0 < (p:ℝ) := by linarith
  have he : 2*(p:ℝ)*edge = ((8*m : ℕ):ℝ) := by push_cast; unfold edge; linarith
  refine ⟨_,disk _ (points_ball p e),rank_three _,?_⟩
  rw [calc_web]
  push_cast
  apply combine h hn hr _ (clique m) (loops m)
  · have ha (i : Fin p) : (∑ j : Cluster m, log (1-dot (rim i) (bead j))) ≤
        -(8*(m:ℝ))*gain := cross_row m (rim_norm i)
    simpa using sum_le_sum (s := univ) (fun i _ => ha i)
  · have ha (i : Fin p) :
        (p:ℝ)*(c/8-3.15/10^8)*2-12-(8*(m:ℝ)+1)/10^12 ≤
        ∑ j ∈ row r i, log (1-dot (rim i) (rim j)) := by
      apply le_trans _ (rim_row hp he i)
      have hl := grid_lower h0 he
      push_cast
      linarith
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum (s := univ) (fun i _ => ha i)

theorem family (N : ℕ) :
    ∃ p q r : ℕ, N ≤ r ∧ N ≤ q ∧ 1 ≤ r ∧ 2 ≤ q ∧ p = q+2*r+1 ∧
    ∃ P : Mat (Ix p q), Lorentz P ∧ P.rank ≤ 3 ∧ c*q*((r:ℝ)+1) < web r P := by
  let p := 10000000000000*(N+1)
  let m := 625250000000*(N+1)
  let r := 2499000000000*(N+1)-1
  let q := 8*m+1
  have hp : p = q+2*r+1 := by unfold p q r m; omega
  refine ⟨p,q,r,by unfold r; omega,by unfold q m; omega,by unfold r; omega,
    by unfold q m; omega,hp,witness hp (by unfold p; omega) (m := m) rfl ?_ ?_⟩
  · unfold p m
    push_cast
    ring
  · rw [← Nat.cast_add_one]
    unfold r p
    rw [Nat.sub_add_cancel (by omega)]
    push_cast
    ring
