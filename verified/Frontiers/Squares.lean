import Frontiers.Prefix
/-! Simultaneous elimination on the two real forms of the signed
complex problem. The unsigned matrix controls both pivot coefficients. -/
noncomputable section
namespace Ice
open Finset Matrix
variable {V : Type} [DecidableEq V] {S : Finset V} {i : V}
  {M N : Matrix V V ℝ}

def Symm (A : Matrix V V ℝ) := ∀ j k, A j k = A k j
structure Pair (A B : Matrix V V ℝ) (R : Finset V) : Prop where
  sym : Symm A
  sym' : Symm B
  diag : ∀ j ∈ R, A j j ≤ B j j
  off : ∀ j ∈ R, ∀ k ∈ R, j ≠ k → |B j k| ≤ - A j k

omit [DecidableEq V] in
lemma Symm.next (h : Symm M) (i : V) : Symm (update M i) := by
  intro j k
  simp only [update,of_apply,h j k,h i k,h i j,mul_comm]

lemma Pair.step (h : Pair M N (insert i S)) (hi : i ∉ S) (p : 0 < M i i) :
    Pair (update M i) (update N i) S := by
  have u := h.diag i (mem_insert_self ..)
  have a (j) (hj : j ∈ S) : |N j i| ≤ - M j i :=
    h.off j (mem_insert_of_mem hj) i (mem_insert_self ..) (by rintro rfl;contradiction)
  refine ⟨h.sym.next i,h.sym'.next i,?_,?_⟩
  · intro j hj
    have z := (schur _ _ _ _ _ _ _ _ _ _ p u (a j hj) (a j hj) (a j hj)
      (h.diag j (mem_insert_of_mem hj))).2
    simp only [update,of_apply,h.sym i j,h.sym' i j,← sq];exact z
  intro j hj k hk ne
  have b : |N i k| ≤ -M i k := by rw [h.sym i k,h.sym' i k];exact a k hk
  exact (schur _ _ _ _ _ _ _ _ _ _ p u
    (h.off _ (mem_insert_of_mem hj) _ (mem_insert_of_mem hk) ne)
    (a j hj) b u).1

omit [DecidableEq V] in
lemma diag_drop (h : Symm M) (hp : 0 < M i i) (j : V) : update M i j j ≤ M j j := by
  rw [update,of_apply,h i j,← sq];exact sub_le_self _ (by positivity)

def quad (S : Finset V) (M : Matrix V V ℝ) (x : V → ℝ) :=
  ∑ j ∈ S, ∑ k ∈ S, M j k * x j * x k
def row (S : Finset V) (M : Matrix V V ℝ) (i : V) (x : V → ℝ) :=
  ∑ j ∈ S, M i j * x j
def centerR (S : Finset V) (M : Matrix V V ℝ) (i : V) (x : V → ℝ) := -row S M i x / M i i

lemma complete_square (h : Symm M) (hi : i ∉ S) (hp : 0 < M i i)
    (x y : V → ℝ) (he : ∀ j ∈ S, y j = x j) :
    quad (insert i S) M y =
      M i i * (y i - centerR S M i x)^2 + quad S (update M i) x := by
  have a : quad (insert i S) M y =
      M i i * y i ^ 2 + 2*y i*row S M i x + quad S M x := by
    unfold quad row
    rw [sum_insert hi,sum_insert hi]
    have l (j) (hj : j ∈ S) :
        (∑ k ∈ insert i S, M j k * y j * y k) =
          M i j*x j*y i + ∑ k ∈ S, M j k * x j * x k := by
      rw [sum_insert hi,h j i, he j hj]
      congr 1;apply sum_congr rfl;intro k hk;rw [he k hk]
    have r : (∑ j ∈ S, M i j * y i * y j) = (∑ j ∈ S, M i j * x j) * y i := by
      rw [sum_mul];apply sum_congr rfl;intro j hj;rw [he j hj];ring
    rw [sum_congr rfl l,r,sum_add_distrib,← sum_mul];ring
  have b : quad S (update M i) x = quad S M x - row S M i x ^ 2 / M i i := by
    unfold quad row
    rw [sq,sum_mul]
    simp_rw [mul_sum,sum_div]
    rw [← sum_sub_distrib]
    apply sum_congr rfl;intro j _
    rw [← sum_sub_distrib]
    apply sum_congr rfl;intro k _
    rw [update,of_apply,h j i];ring
  rw [a,b,centerR]
  field_simp;ring

def plane (S : Finset V) (M N : Matrix V V ℝ) (x : V → ℂ) :=
  quad S M (fun j => (x j).re) + quad S N (fun j => (x j).im)
def center (S : Finset V) (M N : Matrix V V ℝ) (i : V) (x : V → ℂ) : ℂ :=
  ⟨centerR S M i (fun j => (x j).re),centerR S N i (fun j => (x j).im)⟩

lemma plane_step (h : Pair M N (insert i S)) (hi : i ∉ S) (hp : 0 < M i i)
    (x y : V → ℂ) (he : ∀ j ∈ S, y j = x j) :
    M i i * ‖y i - center S M N i x‖^2 + plane S (update M i) (update N i) x ≤
    plane (insert i S) M N y := by
  have z := h.diag i (mem_insert_self ..)
  rw [plane,plane,complete_square h.sym hi hp (fun j => (x j).re) _
    (fun j hj => congrArg Complex.re (he j hj)),
    complete_square h.sym' hi (hp.trans_le z) (fun j => (x j).im) _
      (fun j hj => congrArg Complex.im (he j hj)),Complex.sq_norm,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,center]
  dsimp only
  linarith only [mul_le_mul_of_nonneg_right z (sq_nonneg
    ((y i).im - centerR S N i (fun j => (x j).im)))]
end Ice
