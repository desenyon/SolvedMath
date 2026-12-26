module
public import Spine.Game
public import Mathlib.Order.Bounds.Defs

@[expose] public section
namespace Spine
open Finset
variable {k n q : ℕ}

theorem threshold_sum (k : ℕ) :
    threshold k = 1 + ∑ i ∈ range k, (i+1)^(i+1) := by
  induction k with
  | zero => simp [threshold]
  | succ k ih => rw [threshold, ih, sum_range_succ]; omega

def target (k : ℕ) := if k=0 then 1 else price k

theorem formula (h : 3 ≤ k) :
    target k = 1 + (∑ i ∈ range k, (i+1)^(i+1)) + k^2 := by
  rw [target,ite_eq_right (by omega),price,ite_eq_right (by omega),threshold_sum]

theorem small : target 0 = 1 ∧ target 1 = 4 ∧ target 2 = 11 ∧ target 3 = 42 := by decide

theorem pos_target (k : ℕ) : 0 < target k := by
  unfold target price; rw [threshold_sum]; split <;> omega

theorem upper (hq : 0 < q) (h : Wins (Fin q) k n) : q ≤ target k := by
  let _ : NeZero q := ⟨hq.ne'⟩
  by_cases hk : k=0
  · subst k
    obtain ⟨p,g,_,hw⟩ := h
    by_contra! hq'
    rw [small.1] at hq'
    let x : Fin 0 → Fin q := Fin.elim0
    let y := fun j => if p j x = ⟨0,hq⟩ then (⟨1,hq'⟩ : Fin q) else ⟨0,hq⟩
    rcases hw x y (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) with ⟨j,hj⟩|⟨i,_⟩
    · unfold y at hj
      split at hj
      · next he => rw [he] at hj; exact Nat.zero_ne_one (congrArg Fin.val hj)
      · contradiction
    · exact Fin.elim0 i
  · rw [target,ite_eq_right hk]
    simpa using necessary (by omega : 0 < k) h

theorem achieves (hn : target k ^ (target k ^ k) ≤ n) : Wins (Fin (target k)) k n := by
  by_cases hk : k=0
  · subst k; rw [small.1] at hn ⊢
    have hp : 0 < n := by simp at hn; omega
    exact ⟨fun _ _ => 0,fun _ _ _ => 0,by intros; rfl,
      fun _ _ _ _ => .inl ⟨⟨0,hp⟩,Subsingleton.elim ..⟩⟩
  · let _ : NeZero (target k) := ⟨(pos_target _).ne'⟩
    exact solvable (by omega) (by rw [Fintype.card_fin,target,ite_eq_right hk]) (by simpa)

theorem eventual (k n : ℕ) (hn : target k ^ (target k ^ k) ≤ n) :
    IsGreatest {q : ℕ | 0 < q ∧ Wins (Fin q) k n} (target k) :=
  ⟨⟨pos_target _,achieves hn⟩,fun _ h => upper h.1 h.2⟩

theorem maximum (k : ℕ) :
    IsGreatest {q : ℕ | 0 < q ∧ ∃ n : ℕ, 0 < n ∧ Wins (Fin q) k n} (target k) := by
  refine ⟨⟨pos_target _,_,pow_pos (pos_target k) (target k ^ k),achieves le_rfl⟩,?_⟩
  rintro q ⟨hq,n,_,h⟩
  exact upper hq h

theorem separated_expensive {C : Type} [DecidableEq C] [Inhabited C]
    {S : Family C k} (hk : 3 ≤ k) (hs : deficient S) (hp : separate (colors S)) :
    target k < expense S := by
  have h1 : ∀ i, 2*k*#S ≤ #(colors S i)*#S + k^2 * #(proj S i) := by
    intro i
    let a := #(colors S i)
    let b := #(proj S i)
    change 2*k*#S ≤ a*#S + k^2*b
    by_cases h : 2*k ≤ a
    · exact (Nat.mul_le_mul_right #S h).trans (Nat.le_add_right ..)
    have h' : #S ≤ a*b := col_proj S i
    have hb : (2*k-a)*a ≤ k^2 := by
      have he := Nat.sub_add_cancel (le_of_not_ge h)
      nlinarith [Nat.mul_self_le_mul_self (Nat.le_refl a),
        sq_nonneg ((a:ℤ)-(k:ℤ))]
    have hh := (Nat.mul_le_mul_left (2*k-a) h').trans
      (by rw [← mul_assoc]; exact Nat.mul_le_mul_right b hb : (2*k-a)*(a*b) ≤ k^2*b)
    rw [Nat.sub_mul] at hh; omega
  have hu : #(used S) = ∑ i, #(colors S i) := by
    apply card_biUnion
    intro i _ j _ hij
    exact disjoint_left.mpr fun c h g => hij (hp i j c h g)
  have g := sum_le_sum (s:=univ) (fun i _ => h1 i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,
      sum_add_distrib,← sum_mul,← mul_sum,← hu] at g
  have hc : k^2 < #(used S) := by
    by_contra! he
    have ht := Nat.mul_lt_mul_of_pos_left hs (show 0 < k^2 by positivity)
    unfold mass at ht
    nlinarith [Nat.mul_le_mul_right #S he]
  have := size_min hs
  rw [Fintype.card_fin] at this
  rw [formula hk,← threshold_sum,expense]
  omega

theorem sharp_price {C : Type} [Fintype C] [DecidableEq C] [Inhabited C]
    (hk : 0 < k) (hq : price k < Fintype.card C) :
    IsLeast {t : ℕ | ∃ S : Family C k, deficient S ∧ proper S ∧ expense S = t} (price k) := by
  have h : ∀ S : Family C k, deficient S → proper S → price k ≤ expense S := by
    intro S hs hp
    simpa using lower_cost (by simpa : 0 < Fintype.card (Fin k)) hs hp
  obtain ⟨S,hs,hp,he⟩ := cost_attained hk hq
  refine ⟨⟨S,hs,hp,le_antisymm he (h S hs hp)⟩,?_⟩
  rintro _ ⟨T,ht,hg,rfl⟩
  exact h T ht hg
