module
public import Z.Frame
@[expose] public section
noncomputable section
namespace Vanish
open Equiv

variable {m k : ℕ}
def singletonTurn (s : Fin m) (j : Singles m) : Singles m :=
  ⟨if j.val < s.val then m-(s.val+1)+j.val
   else if j.val=s.val then m-(s.val+2) else j.val-(s.val+1),
   by unfold Singles at j; split_ifs <;> omega⟩

theorem singleton_inj (s : Fin m) : Function.Injective (singletonTurn s) := by
  intro i j e
  have h := congrArg Fin.val e
  simp only [singletonTurn] at h
  apply Fin.ext
  unfold Singles at *
  split_ifs at h <;> omega

def singlePerm (s : Fin m) : Perm (Singles m) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (singleton_inj s))

def rot (s : Fin m) (i : Fin m) : Fin m :=
  ⟨if i.val < s.val+1 then m-(s.val+1)+i.val else i.val-(s.val+1), by split <;> omega⟩

variable [NeZero m]
def shift (s : Fin m) : Fin m := ⟨if s.val+1=m then 0 else s.val+1,by split <;> omega⟩

omit [NeZero m] in
theorem shift_eq (s i : Fin m) : i-shift s = rot s i := by
  apply Fin.ext
  by_cases hi : i < shift s
  · rw [wrap hi]
    change i.val < (shift s).val at hi
    simp only [shift,rot] at *
    split_ifs at * <;> omega
  · rw [Fin.sub_val_of_le (le_of_not_gt hi)]
    change ¬ i.val < (shift s).val at hi
    simp only [shift,rot] at *
    split_ifs at * <;> omega

def bigShift (s : Fin m) : Fin (2*m) := ⟨s.val+1,by omega⟩

def turnTail (s : Fin m) (k : ℕ) : Perm (Tail m k) :=
  Equiv.sumCongr (singlePerm s)
    (Equiv.prodCongr (Equiv.refl _) (Equiv.subRight (bigShift s)))

def turnLow (s : Fin m) (k : ℕ) : Perm (Low m k) :=
  Equiv.sumCongr (Equiv.subRight (shift s)) (turnTail s k)

def turnRow (s : Fin m) (k : ℕ) : Perm (Idx m k) :=
  Equiv.sumCongr (Equiv.subRight (shift s)) (turnLow s k)

def move (s : Fin m) : Idx m k → Idx m k
  | .inl j => if j.val < s.val+1 then .inr (.inl (rot s j)) else .inl (rot s j)
  | .inr (.inl j) => if j.val < s.val+1 then .inl (rot s j) else .inr (.inl (rot s j))
  | .inr (.inr j) => .inr (.inr (turnTail s k j))

theorem move_inj (s : Fin m) : Function.Injective (move (k:=k) s) := by
  have er : Function.Injective (rot s) := by
    intro i j e
    rw [← shift_eq,← shift_eq] at e
    exact sub_left_injective e
  rintro (i|i|i) (j|j|j) he <;> simp only [move] at he <;> (try split_ifs at he) <;>
    simp only [Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,(turnTail s k).injective.eq_iff,
      er.eq_iff] at he ⊢ <;> first | assumption | omega

def turnCol (s : Fin m) (k : ℕ) : Perm (Idx m k) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (move_inj s))

theorem base_turn (s : Fin m) (j : Idx m k) :
    baseCol (turnCol s k j) = turnLow s k (baseCol j) := by
  change baseCol (move s j) = _
  rcases j with j|j|j
  · simp only [move,baseCol,turnLow,sumCongr_apply,Sum.map_inl,Equiv.subRight_apply,shift_eq]
    split_ifs <;> rfl
  · simp only [move,baseCol,turnLow,sumCongr_apply,Sum.map_inl,Equiv.subRight_apply,shift_eq]
    split_ifs <;> rfl
  · rfl
