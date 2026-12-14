import Std

/-!
# Radius-four witness and arithmetic for paper 09

Vertices have breadth-first numbers from 0 to 270880. The proofs below
check the actual parent relation, distances, child counts and weighted
neighbor sums for the witness in Proposition 1. They also derive the
joint layer and tree-product bounds from the integer form of (5), the
optimizer inequality with exact square root, and the exponent ranges.
They do not derive (5) for real matrices. The real spectral theorem, the rank
argument, estimates for the full Randić sum and asymptotic analysis
are outside this file.
-/
namespace SolvedMath.Radius
set_option maxHeartbeats 1200000

/-- Breadth-first numbering. -/
abbrev Vertex := Fin 270881

def depth (i : Nat) : Nat :=
  if i = 0 then 0 else if i < 33 then 1 else if i < 545 then 2
  else if i < 8737 then 3 else 4

def parent (i : Nat) : Nat :=
  if i < 33 then 0 else if i < 8737 then (i - 17) / 16
  else (i + 8703) / 32

def first (i : Nat) : Nat :=
  if i = 0 then 1 else if i < 545 then 16*i + 17 else 32*i - 8703

def branching (i : Nat) : Nat :=
  if i = 0 then 32 else if i < 545 then 16 else if i < 8737 then 32 else 0

def weight (i : Nat) : Nat :=
  if i = 0 then 512 else if i < 33 then 128 else if i < 545 then 32
  else if i < 8737 then 8 else 1

/-- Positions in the first root branch receive negative depth. -/
def mark (i : Nat) : Int :=
  if i = 0 then 0 else if i < 2 then -1 else if i < 33 then 1
  else if i < 49 then -2 else if i < 545 then 2 else if i < 801 then -3
  else if i < 8737 then 3 else if i < 16929 then -4 else 4

def Adj (u v : Vertex) : Prop :=
  (0 < u.val ∧ parent u.val = v.val) ∨ (0 < v.val ∧ parent v.val = u.val)

theorem symmetric (u v : Vertex) : Adj u v → Adj v u := Or.symm

theorem parentLower (i : Nat) (h : 0 < i) : parent i < i := by
  unfold parent
  repeat' first | omega | split

theorem loopless (v : Vertex) : ¬ Adj v v := by
  intro h
  have pair := Or.elim h id id
  have := parentLower v.val pair.1
  omega

/-- The child interval is exact, not only a bound on the degree. -/
theorem childIff (u : Vertex) (i : Nat) :
    (0 < i ∧ i < 270881 ∧ parent i = u.val) ↔
    (first u.val ≤ i ∧ i < first u.val + branching u.val) := by
  unfold first branching parent
  repeat' first | omega | split

theorem depthParent (i : Nat) (hp : 0 < i) (hi : i < 270881) :
    depth (parent i) + 1 = depth i := by
  unfold parent depth
  repeat' first | omega | split

theorem markParent (i : Nat) (hp : 0 < i) (hi : i < 270881) :
    mark (parent i) ≤ mark i + 1 ∧ mark i ≤ mark (parent i) + 1 := by
  unfold parent mark
  repeat' first | omega | split


inductive Walk : Vertex → Vertex → Nat → Prop where
  | stay (u : Vertex) : Walk u u 0
  | extend {u v w n} : Walk u v n → Adj v w → Walk u w (n+1)

theorem rootWalk (u : Vertex) : Walk 0 u (depth u.val) := by
  suffices ∀ i : Nat, ∀ hi : i < 270881, Walk 0 ⟨i, hi⟩ (depth i) from this u.val u.isLt
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases zero : i = 0
    · subst i
      exact Walk.stay 0
    have hp : 0 < i := by omega
    have lt := parentLower i hp
    rw [← depthParent i hp hi]
    exact Walk.extend (ih (parent i) lt (by omega)) (Or.inr ⟨hp, rfl⟩)

theorem walkVariation {u v : Vertex} {n : Nat} (h : Walk u v n) :
    mark u.val ≤ mark v.val + n ∧ mark v.val ≤ mark u.val + n := by
  induction h with
  | stay => omega
  | @extend v w n _ edge ih =>
    rcases edge with ⟨hp, he⟩ | ⟨hp, he⟩
    · have := markParent v.val hp v.isLt
      rw [he] at this
      omega
    · have := markParent w.val hp w.isLt
      rw [he] at this
      omega

def Covers (u : Vertex) (r : Nat) := ∀ v, ∃ n, n ≤ r ∧ Walk u v n

/-- Proposition 1. The root reaches every vertex in at most four steps,
    whereas no vertex reaches both chosen leaves within three steps. -/
theorem radiusFour : Covers 0 4 ∧ ∀ u r, Covers u r → 4 ≤ r := by
  constructor
  · intro v
    refine ⟨depth v.val, ?_, rootWalk v⟩
    unfold depth
    repeat' first | omega | split
  · intro u r c
    obtain ⟨n, hn, pn⟩ := c 8737
    obtain ⟨m, hm, pm⟩ := c 270880
    have left := (walkVariation pn).1
    have right := (walkVariation pm).2
    have l : mark (8737 : Vertex).val = -4 := by decide
    have r' : mark (270880 : Vertex).val = 4 := by decide
    rw [l] at left
    rw [r'] at right
    omega

/-- A vertex is a neighbor exactly when it is the parent, or one of
    the listed children. The parent, when present, has smaller index. -/
theorem neighbors (u v : Vertex) : Adj u v ↔
    (0 < u.val ∧ parent u.val = v.val) ∨
    (first u.val ≤ v.val ∧ v.val < first u.val + branching u.val) := by
  rw [← childIff]
  unfold Adj
  have := v.isLt
  omega

/-- Each summand indexed by a child is valid, has this vertex as
    parent and is separate from the parent of the vertex itself. -/
theorem indexedChild (u : Vertex) (j : Fin (branching u.val)) :
    u.val < first u.val + j.val ∧ first u.val + j.val < 270881 ∧
    parent (first u.val + j.val) = u.val := by
  have h := (childIff u (first u.val + j.val)).mpr (by omega)
  have := parentLower _ h.1
  omega

private theorem constantFold (n c : Nat) (f : Fin n → Nat)
    (h : ∀ i, f i = c) :
    Fin.foldr n (fun i r => f i + r) 0 = n*c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldr_succ]
    have e := ih (fun i => f i.succ) (fun i => h i.succ)
    rw [h 0, Nat.succ_mul]
    change c + Fin.foldr n (fun i r => f i.succ + r) 0 = n*c+c
    rw [e, Nat.add_comm]

def adjSum (i : Nat) (f : Nat → Nat) :=
  (if i = 0 then 0 else f (parent i)) +
  Fin.foldr (branching i) (fun j r => f (first i + j.val) + r) 0

private theorem childWeight (u : Vertex) (j : Fin (branching u.val)) :
    weight (first u.val + j.val) = weight (first u.val) := by
  have hj := j.isLt
  unfold branching at hj
  unfold weight first
  split at hj
  · repeat' first | omega | split
  · split at hj
    · repeat' first | omega | split
    · split at hj
      · repeat' first | omega | split
      · omega

/-- Proposition 1. Each coordinate of A w is exactly 8 w, with
    integer weights 512, 128, 32, 8, 1 according to depth. -/
theorem positiveEigenvector (u : Vertex) :
    0 < weight u.val ∧ adjSum u.val weight = 8 * weight u.val := by
  constructor
  · unfold weight
    repeat' first | omega | split
  · have fold := constantFold (branching u.val) (weight (first u.val))
      (fun j => weight (first u.val + j.val)) (childWeight u)
    unfold adjSum
    rw [fold]
    unfold weight parent first branching
    repeat' first | omega | split

def degree (i : Nat) := branching i + if i = 0 then 0 else 1

/-- Every terminal vertex has degree 1 and its parent has degree 33. -/
theorem leafDegrees (u : Vertex) (hl : 8737 ≤ u.val) :
    degree u.val = 1 ∧ degree (parent u.val) = 33 := by
  unfold degree branching parent
  repeat' first | omega | split

/-- The five level sizes and the strict comparisons after squaring
    the leaf contribution and using rank = n-1 for connected graphs. -/
theorem countsAndViolations :
    33-1 = 32 ∧ 545-33 = 32*16 ∧ 8737-545 = 32*16*16 ∧
    270881-8737 = 32*16*16*32 ∧ 270881-8737 = 8^6 ∧
    270881-1 > 8^6 ∧ (270881-8737)^2 > 33*(8^5)^2 := by decide


/- Algebraic consequences of a family of layer inequalities.
   M,N are two successive sizes, T=S_(j-1) and R=q(q-t_j).
   For x,y positive the section's free parameter is x/y. -/

local macro "expandZ" : tactic => `(tactic|
  (simp only [Int.pow_succ, Int.pow_zero, Int.add_mul, Int.sub_mul, Int.mul_sub,
    Int.mul_add, Int.one_mul, Int.mul_one, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
   <;> try simp only [← Int.mul_assoc]
   all_goals omega))

private theorem squareNonneg (x : Int) : 0 ≤ x^2 := by
  by_cases h : 0 ≤ x
  · exact Int.pow_nonneg h
  have hs := Int.mul_nonneg (a := -x) (b := -x) (by omega) (by omega)
  rw [Int.neg_mul_neg] at hs
  simpa only [Int.pow_succ, Int.pow_zero, Int.one_mul] using hs

/-- Equation (5) after multiplication by T R y². -/
def LayerBound (M N T R : Int) : Prop :=
  ∀ x y : Int, 0 < x → 0 < y →
    (2*x*y - x^2)*M*R + x^2*N ≤ T*R*y^2

/-- Lemma 2, equation (3), with the deficit written as a square.
    This is also the algebra behind the stability step in Theorem 6. -/
theorem jointBound (M N T R : Int) (hM : 0 < M) (hT : 0 < T)
    (h : LayerBound M N T R) :
    4*T*N + R*(2*M-T)^2 ≤ R*T^2 := by
  have h₀ := h T M hT hM
  have id : T*(4*T*N + R*(2*M-T)^2) - T*(R*T^2) =
      4*((2*T*M - T^2)*M*R + T^2*N - T*R*M^2) := by expandZ
  apply Int.le_of_mul_le_mul_left _ hT
  omega

/-- The tree specialization at a = 3/2 and the squared AM-GM
    estimate (9). Here R=q². -/
theorem treeProduct (M N T R : Int) (hM : 0 ≤ M) (hN : 0 ≤ N) (hR : 0 < R)
    (h : LayerBound M N T R) :
    3*M*R+9*N ≤ 4*T*R ∧ 27*M*N ≤ 4*R*T^2 := by
  have h₀ := h 3 2 (by decide) (by decide)
  have factor : (2*3*2-(3:Int)^2)*M*R = 3*M*R := by expandZ
  have rhs : T*R*2^2 = 4*T*R := by expandZ
  have term : (3:Int)^2*N = 9*N := by expandZ
  rw [factor, rhs, term] at h₀
  refine ⟨h₀, ?_⟩
  have h₁ : 0 ≤ 3*M*R+9*N := by
    exact Int.add_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have h₂ := Int.mul_le_mul h₀ h₀ h₁ (by omega)
  have h₃ := squareNonneg (3*M*R-9*N)
  have id : 4*R*(4*R*T^2) - 4*R*(27*M*N) =
      (4*T*R)*(4*T*R) - (3*M*R+9*N)*(3*M*R+9*N)
      + (3*M*R-9*N)^2 := by expandZ
  apply Int.le_of_mul_le_mul_left _ (show 0 < 4*R by omega)
  omega

/-- Real optimization in Theorem 6 reduced to a polynomial identity.
    With ε=a/b and s²=(q+1)b(b-a), the slack times b is a square. -/
theorem optimizerIdentity (q d a b s : Int) :
    b*(((q+2)*b-a-2*s)*(d+1) - (q-d)*(b*d+a)) =
    (b*(d+1)-s)^2 + ((q+1)*b*(b-a)-s^2) := by expandZ

/-- The upper bound whenever the square root is represented exactly. -/
theorem optimizer (q d a b s : Int) (hb : 0 < b) (hs : s^2 = (q+1)*b*(b-a)) :
    (q-d)*(b*d+a) ≤ ((q+2)*b-a-2*s)*(d+1) := by
  have hi := optimizerIdentity q d a b s
  rw [hs, Int.sub_self, Int.add_zero, Int.mul_sub] at hi
  have := squareNonneg (b*(d+1)-s)
  apply Int.le_of_mul_le_mul_left _ hb
  omega

/-- Exponents used for the failure ranges of Corollary 7. -/
theorem exponentRanges (r : Nat) (hr : 1 ≤ r) :
    (r+2 < 2*r ↔ 3 ≤ r) ∧ (r+1 < 2*r-1 ↔ 3 ≤ r) ∧
    (r+1 < 2*r ↔ 2 ≤ r) := by omega

end SolvedMath.Radius
