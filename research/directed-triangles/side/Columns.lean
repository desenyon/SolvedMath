import MergeLimits

/-! The finite vocabulary for a side of size five. A linear form
specifies a coefficient at the gain, the loss, the five upper vertices
and each possible incidence word in the opposite side. -/
namespace Triangle.Strict.Five

abbrev K := Fin 5
abbrev Mask := K → Bool
abbrev Diagram := K → Mask

def five {α : Type} (a b c d e : α) : K → α
  | ⟨0,_⟩ => a
  | ⟨1,_⟩ => b
  | ⟨2,_⟩ => c
  | ⟨3,_⟩ => d
  | ⟨4,_⟩ => e

theorem exhaustive : ∀ i : K, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide +kernel

def every (m : Mask) := m 0 && m 1 && m 2 && m 3 && m 4
def someBit (m : Mask) := m 0 || m 1 || m 2 || m 3 || m 4

@[simp] theorem every_iff {m : Mask} : every m ↔ ∀ i, m i = true := by
  simp only [every,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ i
    rcases exhaustive i with rfl|rfl|rfl|rfl|rfl <;> assumption
  exact fun h => ⟨⟨⟨⟨h 0,h 1⟩,h 2⟩,h 3⟩,h 4⟩

@[simp] theorem someBit_iff {m : Mask} : someBit m ↔ ∃ i, m i = true := by
  simp only [someBit,Bool.or_eq_true]
  constructor
  · rintro ((((h|h)|h)|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    exact ⟨4,h⟩
  rintro ⟨i,h⟩
  rcases exhaustive i with rfl|rfl|rfl|rfl|rfl <;> tauto

inductive Way where
  | blank | send | receive
deriving DecidableEq

abbrev Word := K → Way

def sends (d : Word) (i : K) : Bool := decide (d i = .send)
def receives (d : Word) (i : K) : Bool := decide (d i = .receive)

def legal (g : Diagram) (d : Word) : Bool :=
  every fun i => !sends d i || every fun j => !g i j || !receives d j

inductive Column where
  | gain | loss | upper (i : K) | lower (d : Word)

abbrev Form := Column → ℤ

def allWays (f : Way → Bool) := f .blank && f .send && f .receive

theorem allWays_iff {f : Way → Bool} : allWays f ↔ ∀ d, f d = true := by
  simp only [allWays,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩ d
    cases d <;> assumption
  exact fun h => ⟨⟨h _,h _⟩,h _⟩

def allWords (f : Word → Bool) : Bool :=
  allWays fun a => allWays fun b => allWays fun c => allWays fun d =>
    allWays fun e => f (five a b c d e)

theorem allWords_iff {f : Word → Bool} : allWords f ↔ ∀ d, f d = true := by
  simp only [allWords,allWays_iff]
  constructor
  · intro h d
    have eq : five (d 0) (d 1) (d 2) (d 3) (d 4) = d := by
      funext i
      rcases exhaustive i with rfl|rfl|rfl|rfl|rfl <;> rfl
    exact eq ▸ h (d 0) (d 1) (d 2) (d 3) (d 4)
  exact fun h _ _ _ _ _ => h _

def passes (g : Diagram) (f : Form) : Bool :=
  decide (0 < f .gain) && decide (0 ≤ f .loss) &&
    every (fun i => decide (0 ≤ f (.upper i))) &&
    allWords fun d => !legal g d || decide (0 ≤ f (.lower d))

def times (n : ℤ) (f : Form) : Form := fun j => n*f j

def gain : Form
  | .gain => 1
  | _ => 0

def loss : Form
  | .loss => 1
  | _ => 0

def excess : Form := loss + times 4 gain

def units (m : Mask) : Form
  | .upper i => if m i then 1 else 0
  | _ => 0

def region (f : Word → Bool) : Form
  | .lower d => if f d then 1 else 0
  | _ => 0

def full : Mask := fun _ => true
def singleton (i : K) : Mask := fun j => decide (j=i)
def compl (m : Mask) : Mask := fun j => !m j
def hits (d : Word) (m : Mask) := someBit fun j => m j && sends d j
def misses (d : Word) (m : Mask) := someBit fun j => m j && !receives d j
def confined (d : Word) (m : Mask) := every fun j => !sends d j || m j

def jointRow (m : Mask) : Form :=
  times 4 excess + loss -
    times 4 (region fun d => hits d full || misses d m) -
    times 6 (region fun d => hits d full && !hits d m)

def partialRow (m : Mask) : Form :=
  excess - times 3 (units m) - times 2 (region fun d => hits d (compl m))

def gapRow : Form :=
  times 5 (region (fun _ => true) - units full) - times 2 loss - gain

def missedAt (i : K) := region fun d => !receives d i

def levelRow (g : Diagram) (i : K) : Form :=
  times 3 (missedAt i) - loss + units full - units (singleton i) - times 3 (units (g i))

def sinkRow (g : Diagram) (i : K) : Form :=
  excess + times 3 (region fun d => sends d i) - times 2 (missedAt i) -
    times 3 (units fun j => decide (j ≠ i) && !g j i)

def commonRow (m : Mask) (s : Word → Bool) : Form :=
  times 3 (region fun d => s d && !misses d m) - region s

def costRow (m : Mask) (s : Word → Bool) : Form :=
  excess - units m - times 2 (region fun d => !s d)

end Triangle.Strict.Five
