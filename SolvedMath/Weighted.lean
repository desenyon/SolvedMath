import Std

/-!
# Weighted complementary sequences, Section 5

This file formalizes the complete seven-bit graph certificate in Section 5
for k = q = 3. Both weight orders are covered. The maximal mean weight of a
paired cycle in the graph reachable from *any* admissible start is one. Lean
checks the graph construction by evaluation of the definitions below. The
walk and reachability arguments are proved separately, for arbitrary lengths.

The interpretation of the graph as the jump sequence, the asymptotic
theorem and the formulas for other shifts are not formalized here.
-/

namespace SolvedMath.Weighted

/-- Binary words read most significant bit first, including leading zeros.
The bit mask excludes two adjacent ones. -/
def words : List Nat :=
  (List.range 128).filter fun x => (x &&& (x >>> 1)) == 0

def bit (x j : Nat) : Nat := (x >>> (6 - j)) % 2

/-- The four gaps from the paper, with j numbered from zero. -/
def gap (u v x j : Nat) : Nat := 2 + u * bit x j + v * bit x (j+3)

def bitsAfter (u v x : Nat) : List Nat :=
  (List.range 4).flatMap fun j =>
    List.replicate (gap u v x j - 1) 0 ++ [1]

/-- Each pair is (target word, signed edge weight). The list index is s. -/
def edges (u v x : Nat) : List (Nat × Int) :=
  let bits := bitsAfter u v x
  (List.range (gap u v x 0)).map fun s =>
    let y := (bits.drop s).take 7
    (y.foldl (fun a b => 2*a+b) 0, Int.ofNat (v * (y.take 3).sum) - Int.ofNat s)

def potential (u x : Nat) : Int :=
  if u == 1 then
    if [17,18,20,33,34,80,81,82].contains x then 1 else 0
  else if x == 17 then 2
  else if [5,9,10,18,20,33,34,36].contains x then 1 else 0

/-- Check word lengths, closure and the potential inequality (13). -/
def check (u v : Nat) : Bool :=
  words.all fun x =>
    decide (gap u v x 0 + 6 ≤ (bitsAfter u v x).length) &&
    (edges u v x).all fun e =>
      words.contains e.1 && (edges u v e.1).all fun f =>
        decide (f.2 - e.2 + potential u x - potential u f.1 ≤ 1)

def pairCount (u v : Nat) : Nat :=
  (words.map fun x => ((edges u v x).map fun e => (edges u v e.1).length).sum).sum

/-- Predecessor closure to a specified depth, starting with the loop vertex. -/
def layers (u v target : Nat) : Nat → List Nat
  | 0 => [target]
  | n+1 =>
    let old := layers u v target n
    words.filter fun x =>
      old.contains x || (edges u v x).any fun e => old.contains e.1

def sizes (u v target : Nat) : List Nat :=
  (List.range 5).map fun n => (layers u v target n).length

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem wordCount : words.length = 34 := by decide +kernel

theorem order12 : check 1 2 = true := by decide +kernel
theorem order21 : check 2 1 = true := by decide +kernel

theorem counts : pairCount 1 2 = 298 ∧ pairCount 2 1 = 313 := by decide +kernel

theorem reach12 : layers 1 2 40 4 = words := by decide +kernel
theorem reach21 : layers 2 1 72 4 = words := by decide +kernel

theorem layerSizes : sizes 1 2 40 = [1,7,21,30,34] ∧
    sizes 2 1 72 = [1,5,18,28,34] := by decide +kernel


/-- Reachability along individual edges. No restriction on the parity of
the path to the first vertex of the paired cycle is necessary. -/
inductive Reaches (u v : Nat) : Nat → Nat → Prop
  | refl (x) : Reaches u v x x
  | step {x y z a} : (y,a) ∈ edges u v x → Reaches u v y z → Reaches u v x z

/-- The computed predecessor sets give actual paths in the graph. -/
theorem reaches_of_mem {u v target x n : Nat}
    (hx : x ∈ layers u v target n) : Reaches u v x target := by
  induction n generalizing x with
  | zero =>
    have he : x = target := List.mem_singleton.mp hx
    exact he ▸ Reaches.refl x
  | succ n ih =>
    simp only [layers, List.mem_filter, Bool.or_eq_true, List.contains_iff_mem,
        List.any_eq_true] at hx
    rcases hx.2 with h | ⟨⟨y,a⟩, hy, hmem⟩
    · exact ih h
    · exact .step hy (ih hmem)

/-- A path of n paired edges, with signed total w. The two edge weights
a and b contribute b - a, in that order. -/
inductive Walk (u v : Nat) : Nat → Nat → Nat → Int → Prop
  | nil (x) : Walk u v x x 0 0
  | step {x y z finish n a b w} :
      (y,a) ∈ edges u v x → (z,b) ∈ edges u v y →
      Walk u v z finish n w →
      Walk u v x finish (n+1) (b-a+w)

theorem edgeInfo {u v x y : Nat} {a : Int} (hc : check u v = true)
    (hx : x ∈ words) (e : (y,a) ∈ edges u v x) :
    y ∈ words ∧ ∀ z b, (z,b) ∈ edges u v y →
       b - a + potential u x - potential u z ≤ 1 := by
  have localCheck := List.all_eq_true.mp hc x hx
  have first := List.all_eq_true.mp (Bool.and_eq_true_iff.mp localCheck).2 (y,a) e
  obtain ⟨hy, bound⟩ := Bool.and_eq_true_iff.mp first
  refine ⟨List.contains_iff_mem.mp hy, ?_⟩
  intro z b f
  exact of_decide_eq_true (List.all_eq_true.mp bound (z,b) f)

/-- Sum inequality (13) along an arbitrary paired walk. -/
theorem walkBound {u v x z n : Nat} {w : Int} (hc : check u v = true)
    (hx : x ∈ words) (path : Walk u v x z n w) :
    w + potential u x - potential u z ≤ (n : Int) := by
  induction path with
  | nil => omega
  | step e f _ ih =>
    obtain ⟨hy, bound⟩ := edgeInfo hc hx e
    have hpair := bound _ _ f
    have hrest := ih (edgeInfo hc hy f).1
    omega

/-- A maximum cycle mean of exactly one in integer form. Every nonempty
closed paired walk from an admissible word has weight at most its length.
From any admissible start we can reach a one-pair loop with weight one. -/
def Sharp (u v : Nat) : Prop :=
  (∀ x n w, x ∈ words → 0 < n → Walk u v x x n w → w ≤ (n : Int)) ∧
  (∀ start, start ∈ words →
     ∃ x, x ∈ words ∧ Reaches u v start x ∧ Walk u v x x 1 1)

theorem sharp_of_checks {u v target : Nat}
    (hc : check u v = true) (ht : target ∈ words)
    (hr : layers u v target 4 = words) (hloop : Walk u v target target 1 1) :
    Sharp u v := by
  constructor
  · intro x n w hx _ path
    have := walkBound hc hx path
    omega
  · intro start hs
    exact ⟨target, ht, reaches_of_mem (n := 4) (hr.symm ▸ hs), hloop⟩

/-- The displayed loop 0101000 → 0010010 → 0101000. -/
theorem loop12 : Walk 1 2 40 40 1 1 := by
  exact Walk.step (u := 1) (v := 2) (x := 40) (y := 18) (a := 1) (b := 2)
    (by decide +kernel) (by decide +kernel) (.nil 40)

/-- The displayed loop 1001000 → 0010101 → 1001000. -/
theorem loop21 : Walk 2 1 72 72 1 1 := by
  exact Walk.step (u := 2) (v := 1) (x := 72) (y := 21) (a := -1) (b := 0)
    (by decide +kernel) (by decide +kernel) (.nil 72)

/-- Both orders of the two positive weights with sum three. -/
theorem maxMeanOne : Sharp 1 2 ∧ Sharp 2 1 := by
  exact ⟨sharp_of_checks order12 (by decide +kernel) reach12 loop12,
         sharp_of_checks order21 (by decide +kernel) reach21 loop21⟩

/-- Exact zero-based offsets of the arrows in both displayed loops. -/
theorem loopOffsets :
    (edges 1 2 40)[1]? = some (18,1) ∧ (edges 1 2 18)[0]? = some (40,2) ∧
    (edges 2 1 72)[2]? = some (21,-1) ∧ (edges 2 1 21)[1]? = some (72,0) := by
  decide +kernel

/-- Section 3, shifting the pairing by one edge. Appending and prepending
one edge reverses the alternating sum of the intervening paired path. -/
theorem shiftPairing {u v x z n : Nat} {w : Int} (path : Walk u v x z n w)
    {start finish : Nat} {a b : Int} (left : (x,a) ∈ edges u v start)
    (right : (finish,b) ∈ edges u v z) :
    Walk u v start finish (n+1) (b-a-w) := by
  induction path generalizing start a with
  | nil =>
    rw [show b-a-0 = b-a+0 by omega]
    exact .step left right (.nil finish)
  | @step x y z dest n c d t e f _ ih =>
    rw [show b-a-(d-c+t) = c-a+(b-d-t) by omega]
    exact .step left e (ih f right)

/-- Rotating a nonempty closed walk yields another closed walk, with
the same length and the opposite signed weight. -/
theorem rotateCycle {u v x n : Nat} {w : Int} (hc : check u v = true)
    (hx : x ∈ words) (hn : 0 < n) (path : Walk u v x x n w) :
    ∃ y, y ∈ words ∧ Reaches u v x y ∧ Walk u v y y n (-w) := by
  cases path with
  | nil => omega
  | @step _ y z _ m a b t e f rest =>
    refine ⟨y, (edgeInfo hc hx e).1, .step e (.refl y), ?_⟩
    rw [show -(b-a+t) = a-b-t by omega]
    exact shiftPairing rest f e

/-- The matching lower bound for *all* closed walks, including the
empty walk. Rotating the attaining loops also gives weight minus one. -/
theorem lowerBound {u v x n : Nat} {w : Int} (hc : check u v = true)
    (hx : x ∈ words) (path : Walk u v x x n w) : -(n : Int) ≤ w := by
  by_cases hn : 0 < n
  · obtain ⟨_, hy, _, hrot⟩ := rotateCycle hc hx hn path
    have := walkBound hc hy hrot
    omega
  · cases path <;> omega

end SolvedMath.Weighted
