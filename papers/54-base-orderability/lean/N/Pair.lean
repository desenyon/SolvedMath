module
public import N.Match

@[expose] public section
namespace DM
open Set

def mate : Pt → Pt := ![1,0,3,2,5,4,7,6,9,8,11,10]
theorem invol : ∀ i, mate (mate i) = i := by decide
theorem distinct : ∀ i, mate i ≠ i := by decide

def Transversal (S : Set Pt) : Prop := ∀ i, mate i ∈ S ↔ i ∉ S

theorem trans_swap {S : Set Pt} (h : Transversal S) {i : Pt} (_a : i ∈ S) :
    Transversal (replaceOne S i (mate i)) := by
  intro j
  have b : mate j = i ↔ j = mate i := by
    constructor
    · intro q
      rw [←q,invol]
    rintro rfl
    exact invol _
  have c : mate j = mate i ↔ j = i := by
    rw [←invol j,←invol i]
    simp only [invol]
    exact ⟨fun g => by simpa only [invol] using congrArg mate g, fun g => congrArg mate g⟩
  simp only [replaceOne,mem_insert_iff,mem_sdiff,mem_singleton_iff,b,c,h j]
  have hi := distinct i
  grind

theorem pair_order : Order Transversal := by
  intro X Y x y
  have g {S T : Set Pt} (a : Transversal S) (b : Transversal T) :
      MapsTo mate (S \ T) (T \ S) :=
    fun i h => ⟨(b i).mpr h.2,fun t => (a i).mp t h.1⟩
  refine ⟨mate,⟨g x y,?_,?_⟩,?_⟩
  · intro i _ j _ he
    simpa only [invol] using congrArg mate he
  · exact fun j h => ⟨mate j,g y x h,invol j⟩
  intro i hi
  exact ⟨trans_swap x hi.1,by simpa only [invol] using trans_swap y (g x y hi).1⟩

def separated (x : ℕ) : Bool :=
  vertices.all fun i => x.testBit i.val != x.testBit (mate i).val

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem test : ∀ i j : Fin 64, let x := i.val*64+j.val
    (book.testBit x && book.testBit (4095 ^^^ x) && separated x) = false := by
  decide +kernel

set_option exponentiation.threshold 4096 in
theorem bound {x : ℕ} (a : book.testBit x = true) : x < 4096 := by
  by_contra! h
  have z : book < 2^4096 := by rw [←Nat.one_shiftLeft]; decide +kernel
  exact (Nat.not_le.mpr z) ((Nat.pow_le_pow_right (by decide) h).trans
    (Nat.ge_two_pow_of_testBit a))

theorem complement_code {x y : ℕ} (a : book.testBit x = true) (b : book.testBit y = true)
    (hc : decode y = (decode x)ᶜ) : y = 4095 ^^^ x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor,show 4095 = 2^12-1 by rfl,Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 12
  · have hi' : (⟨i,hi⟩ : Pt) ∈ decode y ↔ (⟨i,hi⟩ : Pt) ∉ decode x := by rw [hc]; rfl
    change y.testBit i = true ↔ ¬x.testBit i = true at hi'
    cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all
  have gt : 4096 ≤ 2^i := Nat.pow_le_pow_right (i := 12) (j := i) (n := 2) (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow ((bound b).trans_le gt),
    Nat.testBit_lt_two_pow ((bound a).trans_le gt)]
  simp [hi]

theorem obstruction {X : Set Pt} (p : Family X) (q : Family Xᶜ) (t : Transversal X) : False := by
  obtain ⟨x,hx,rfl⟩ := p
  obtain ⟨y,hy,he⟩ := q
  have sep : separated x = true := by
    rw [separated,List.all_eq_true]
    intro i _
    have e : x.testBit (mate i).val = true ↔ ¬ x.testBit i.val = true := t i
    cases w : x.testBit i.val <;> cases z : x.testBit (mate i).val <;> simp_all
  rw [complement_code hx hy he] at hy
  have lt := bound hx
  have h := test ⟨x/64,by omega⟩ ⟨x%64,by omega⟩
  dsimp only at h
  rw [show x/64*64+x%64 = x by omega,hx,hy,sep] at h
  contradiction
