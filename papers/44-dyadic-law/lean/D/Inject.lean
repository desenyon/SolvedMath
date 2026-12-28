module
public import D.Coins

@[expose] public section
noncomputable section
namespace Dyadic
open Matrix Finset
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {k s : ℕ}
variable {A B : M I J} {c : V (Fin (k+1))} {w : V I}

def tag (s : ℕ) (A : M I J) (x : V I) : V (Fin s) := fun i => x ⬝ᵥ walk A i

def shift (s : ℕ) (A : M I J) (x : V I) :=
  x - Function.invFun (tag s A) (tag s A x)

theorem shift_quiet (s : ℕ) (A : M I J) (x : V I) : Quiet A s (shift s A x) := by
  have e := Function.invFun_eq (f:=tag s A) (b:=tag s A x) ⟨x,rfl⟩
  intro i hi
  rw [shift,sub_dotProduct,sub_eq_zero]
  exact (congrFun e ⟨i,hi⟩).symm

def move (s : ℕ) (A : M I J) (x : V I) :=
  A + vecMulVec (shift s A x) (probe Aᵀ s)

theorem Good.movePast (h : Good A s) (x : V I) : Past A (move s A x) s :=
  alter (shift_quiet s A x) h.swap.probe.1

theorem Hit.decode {x y : V I} (h : Hit c w A) (g : Hit c w B)
    (e : move k A x = move k B y) (f : tag k A x = tag k B y) : A=B ∧ x=y := by
  have aux := h.1.movePast x
  rw [e] at aux
  have ab := aux.chain (g.1.movePast y).symm
  have z := congrArg (fun C => walk C (k+1)) e
  change walk (move k A x) _ = walk (move k B y) _ at z
  rw [move,move,advance (shift_quiet k A x) h.1.swap.probe,
    advance (shift_quiet k B y) g.1.swap.probe,h.2,g.2,ab.target_eq] at z
  have hv := add_left_cancel z
  unfold move at e
  rw [ab.swap.probe,hv] at e
  obtain rfl := add_right_cancel e
  unfold shift at hv
  rw [f] at hv
  exact ⟨rfl,sub_left_inj.mp hv⟩

variable [DecidableEq I] [DecidableEq J]

theorem hit_count (c : V (Fin (k+1))) (w : V I) :
    count (Hit c w : M I J → Prop) * 2^Fintype.card I * 2^(k/2) ≤
    Fintype.card (M I J) * 2^k := by
  have hh : count (fun p : M I J × V I => Hit c w p.1) ≤
      count (fun p : M I J × V (Fin k) => Stage c w k p.1) := by
    apply count_inj (fun p => (move k p.1 p.2, tag k p.1 p.2))
    · exact fun p h => (h.1.movePast p.2).stage le_rfl h.stage
    · rintro ⟨A,x⟩ ⟨B,y⟩ h g e
      obtain ⟨a,b⟩ := Hit.decode h g (congrArg Prod.fst e) (congrArg Prod.snd e)
      exact Prod.ext a b
  rw [count_prod,count_prod,sizeV,sizeV,Fintype.card_fin] at hh
  apply (Nat.mul_le_mul_right _ hh).trans
  rw [Nat.mul_comm _ (2^(k/2)),← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (stage_bound c w)

omit [DecidableEq I] [DecidableEq J] in
theorem spans (A : M I J) (s : ℕ) (hg : ∀ i < s, ∃ x, Test A i x)
    (w : V I) (hw : ∀ x, Quiet A s x → x ⬝ᵥ w = 0) :
    ∃ c : V (Fin s), w = ∑ i, c i • walk A i := by
  induction s generalizing w with
  | zero =>
    refine ⟨0,?_⟩
    simp only [Finset.univ_eq_empty,Finset.sum_empty]
    exact dotProduct_eq_zero_iff.mp fun x => (dotProduct_comm _ _).trans
      (hw x (fun j hj => by omega))
  | succ s ih =>
    obtain ⟨t,ht⟩ := hg s (by omega)
    let a := t ⬝ᵥ w
    have ww (x : V I) (hx : Quiet A s x) : x ⬝ᵥ (w - a • walk A s) = 0 := by
      have he : Quiet A (s+1) (x - (x ⬝ᵥ walk A s) • t) := by
        intro j hj
        rw [sub_dotProduct,smul_dotProduct,smul_eq_mul]
        by_cases h : j=s
        · rw [h,ht.2,_root_.mul_one,sub_self]
        rw [hx j (by omega),ht.1 j (by omega)]; simp
      have H := hw _ he
      rw [sub_dotProduct,smul_dotProduct,smul_eq_mul] at H
      rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,_root_.mul_comm]
      exact H
    obtain ⟨c,hc⟩ := ih (fun i hi => hg i (by omega)) _ ww
    refine ⟨Fin.snoc c a,?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc,Fin.snoc_last,Fin.val_castSucc,Fin.val_last]
    exact sub_eq_iff_eq_add.mp hc

omit [DecidableEq I] [DecidableEq J] in
theorem lost (h : Good A k) (g : ¬ ∃ x, Test A (k+1) x) :
    ∃ c : V (Fin (k+1)), Hit c 0 A := by
  obtain ⟨c,hc⟩ := spans A (k+1) (fun i hi => (h i (by omega)).1) (walk A (k+1))
    (fun x hx => (two _).resolve_right (fun e => g ⟨x,hx,e⟩))
  exact ⟨c,h,by rw [target,_root_.zero_add,hc]⟩
