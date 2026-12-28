module
public import D.Base

@[expose] public section
noncomputable section
namespace Dyadic
open Matrix Finset
variable {I J : Type} [Fintype I] [Fintype J]

def walk : {U W : Type} → [Fintype U] → [Fintype W] → M U W → ℕ → V U
  | _, _, _, _, _, 0 => 1
  | _, _, _, _, A, k+1 => A *ᵥ walk Aᵀ k

def Past (A B : M I J) (s : ℕ) : Prop :=
  ∀ i ≤ s, walk A i = walk B i ∧ walk Aᵀ i = walk Bᵀ i

variable {A B : M I J} {s i j : ℕ}

theorem Past.symm (h : Past A B s) : Past B A s :=
  fun i hi => ⟨(h i hi).1.symm,(h i hi).2.symm⟩

theorem Past.chain {C : M I J} (h : Past A B s) (g : Past B C s) : Past A C s :=
  fun i hi => ⟨(h i hi).1.trans (g i hi).1,(h i hi).2.trans (g i hi).2⟩

theorem Past.mono (h : Past A B s) (hi : i ≤ s) : Past A B i :=
  fun j hj => h j (hj.trans hi)

theorem Past.swap (h : Past A B s) : Past Aᵀ Bᵀ s :=
  fun i hi => ⟨(h i hi).2,(h i hi).1⟩

def Quiet (A : M I J) (s : ℕ) (x : V I) : Prop :=
  ∀ j < s, x ⬝ᵥ walk A j = 0

def Test (A : M I J) (s : ℕ) (x : V I) : Prop :=
  Quiet A s x ∧ x ⬝ᵥ walk A s = 1

def Good (A : M I J) (s : ℕ) : Prop :=
  ∀ j ≤ s, (∃ x, Test A j x) ∧ (∃ y, Test Aᵀ j y)

theorem Good.mono (h : Good A s) (hi : i ≤ s) : Good A i :=
  fun j hj => h j (hj.trans hi)

theorem Good.swap (h : Good A s) : Good Aᵀ s :=
  fun i hi => ⟨(h i hi).2,(h i hi).1⟩

theorem Past.test (h : Past A B s) (hi : i ≤ s) (x : V I) :
    Test A i x ↔ Test B i x := by
  unfold Test Quiet
  rw [(h _ hi).1]
  apply and_congr_left'
  exact forall_congr' fun j => forall_congr' fun hj => by rw [(h j (by omega)).1]

theorem Past.good (h : Past A B s) (g : Good A s) : Good B s :=
  fun i hi => ⟨(exists_congr (h.test hi)).mp (g i hi).1,
    (exists_congr (h.swap.test hi)).mp (g i hi).2⟩

open Classical in
def probe (A : M I J) (s : ℕ) : V I :=
  if h : ∃ x, Test A s x then h.choose else 0

theorem Good.probe (h : Good A s) : Test A s (Dyadic.probe A s) := by
  have hh := (h s le_rfl).1
  rw [Dyadic.probe,dite_eq_left hh]
  exact hh.choose_spec

theorem Past.probe (h : Past A B s) : Dyadic.probe A s = Dyadic.probe B s := by
  have e : Test A s = Test B s := funext fun x => propext (h.test le_rfl x)
  unfold Dyadic.probe
  rw [e]

theorem alter {x : V I} {y : V J} (hx : Quiet A s x) (hy : Quiet Aᵀ s y) :
    Past A (A + vecMulVec x y) s := by
  intro i hi
  induction i with
  | zero => simp [walk]
  | succ i ih =>
    obtain ⟨e,f⟩ := ih (by omega)
    constructor
    · rw [walk,walk,← f,add_mulVec,vecMulVec_mulVec,hy i (by omega)]
      simp
    · rw [walk,walk,transpose_transpose,transpose_transpose,← e,transpose_add,
        transpose_vecMulVec,add_mulVec,vecMulVec_mulVec,hx i (by omega)]
      simp

theorem advance {x : V I} {y : V J} (hx : Quiet A s x) (hy : Test Aᵀ s y) :
    walk (A + vecMulVec x y) (s+1) = walk A (s+1) + x := by
  rw [walk,walk,← ((alter hx hy.1) s le_rfl).2,add_mulVec,vecMulVec_mulVec,hy.2]
  simp

theorem slide (A : M I J) (i j : ℕ) :
    walk A (i+1) ⬝ᵥ walk A j = walk Aᵀ i ⬝ᵥ walk Aᵀ (j+1) := by
  rw [dotProduct_comm,walk, dotProduct_mulVec, walk,mulVec_transpose,
    transpose_transpose,dotProduct_comm]

theorem center (A : M I J) (e : i+j=2*s+1) (hi : s < i) :
    walk A i ⬝ᵥ walk A j = walk A (s+1) ⬝ᵥ walk A s := by
  induction i generalizing I J j with
  | zero => omega
  | succ i ih =>
    by_cases h : s = i
    · subst i
      rw [show j=s by omega]
    rw [slide,ih Aᵀ (by omega) (by omega),slide,transpose_transpose,dotProduct_comm]

theorem Past.pair (h : Past A B s) (e : i+j ≤ 2*s) (hj : j ≤ s) :
    walk A i ⬝ᵥ walk A j = walk B i ⬝ᵥ walk B j := by
  induction i generalizing I J j with
  | zero => rw [(h 0 (by omega)).1,(h j hj).1]
  | succ i ih =>
    by_cases hi : i+1 ≤ s
    · rw [(h _ hi).1,(h _ hj).1]
    rw [slide,slide B]
    apply ih h.swap <;> omega
