import Admissible

/-! Labels 0 and 1 point to 2. Order both 0,1 and the remaining
pair 3,4 so that any edge in each pair points forward. The other
six unordered pairs have three states each. -/
namespace Triangle.Strict.Five
noncomputable section
open scoped Classical

def forward (c : Way) := decide (c = .send)
def backward (c : Way) := decide (c = .receive)

def face (a b : Bool) (c d e f g h : Way) : Diagram :=
  five (five false a true (forward c) (forward d))
       (five false false true (forward e) (forward f))
       (five false false false (forward g) (forward h))
       (five (backward c) (backward e) (backward g) false b)
       (five (backward d) (backward f) (backward h) false false)

def Forbidden (g : Diagram) : Prop :=
  ∀ {V : Type} [Fintype V] {r : V → V → Prop} {x y : V} {p q : V → ℤ} {a : ℤ},
    Problem r x y p q a g → False

structure Entry where
  target : Diagram
  perm : K → K
  deny : Forbidden target

def accept (g : Diagram) (t : Entry) := !possible g || presents g t.target t.perm

theorem checked {g : Diagram} {t : Entry} (h : accept g t = true) : Forbidden g := by
  intro V _ r x y p q a b
  rw [accept,b.passes_filter,Bool.not_true,Bool.false_or] at h
  exact t.deny (b.relabel h)

def pick (w : Way) (a b c : Entry) :=
  match w with
  | .blank => a
  | .send => b
  | .receive => c

def fitsPage (a b : Bool) (c : Way) (f : Way → Way → Way → Way → Way → Entry) :=
  allWays fun d => allWays fun e => allWays fun u => allWays fun v => allWays fun w =>
    accept (face a b c d e u v w) (f d e u v w)

theorem page_forbids {a b : Bool} {c : Way} {f : Way → Way → Way → Way → Way → Entry}
    (ok : fitsPage a b c f = true) (d e u v w : Way) :
    Forbidden (face a b c d e u v w) := by
  simp only [fitsPage,allWays_iff] at ok
  exact checked (ok d e u v w)

end
end Triangle.Strict.Five
