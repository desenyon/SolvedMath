import Frontiers.Minor
import Frontiers.EntropyBound
/-! Controlling elimination costs without imposing an enumeration of V.
The log determinant of the processed set records the unused part of the
prefix bound. Its weight decreases when the next degree increases. -/
noncomputable section
namespace Ice
open Stars Real Finset Matrix
variable {V E : Type} [DecidableEq V]
def diagCost (d : ℝ) := d + 1/d
lemma dc_pos {d : ℝ} (h : 1 ≤ d) : 0 < diagCost d := by
  have : 0 < d := by linarith
  unfold diagCost;positivity

def credit (A : Matrix V V ℝ) (d : V → ℝ) (S : Finset V) :=
  log (minor A S) - ∑ i ∈ S, (log (diagCost (d i)) - 2 * (w (d i)/d i))

structure Funded (A : Matrix V V ℝ) (d : V → ℝ) : Prop where
  deg : ∀ i, 1 ≤ d i
  diag : ∀ i, A i i ≤ diagCost (d i)
  pos : ∀ S, 0 < minor A S
  bound : ∀ S, 0 ≤ credit A d S

variable [Fintype E]
def pinnedGraph (G : Host V E) : Matrix V V ℝ :=
  Matrix.of fun i j => (if i = j then diagCost (D G i) else 0) - Palette.adjacent G i j

theorem graph_funded (G : Host V E) (hd : ∀ i, 0 < degree G i) :
    Funded (pinnedGraph G) (D G) := by
  have d (i) : 1 ≤ D G i := by unfold D;exact_mod_cast (hd i : 1 ≤ degree G i)
  have claim (S : Finset V) : 0 < minor (pinnedGraph G) S ∧ 0 ≤ credit (pinnedGraph G) (D G) S := by
    let B := 1 - normAdj (signedPart G S (fun _ _ => 1)) (fun i => D G i.val)
    have a : 0 < B.det ∧ -log B.det ≤ 2 * ∑ i : S, w (D G i.val)/D G i.val :=
      principal G hd S (fun _ _ => 1) (by intros;rfl) (by intros;simp)
    let u (i : S) := scale (D G i.val)
    have up (i) : 0 < u i := scalePos (d i.val)
    have eq : (pinnedGraph G).submatrix (fun i : S => i.val) (fun i : S => i.val) =
        diagonal u * B * diagonal u := by
      ext i j
      rw [mul_diagonal,diagonal_mul,submatrix_apply]
      have v := (up i).ne'
      have z := (up j).ne'
      change (if i.val = j.val then diagCost (D G i.val) else 0) - Palette.adjacent G i.val j.val =
        u i * ((1 : Matrix S S ℝ) i j - 1 * Palette.adjacent G i.val j.val / (u i * u j)) * u j
      rw [one_apply,one_mul]
      by_cases e : i = j
      · subst j;rw [if_pos rfl,if_pos rfl]
        have l : u i ^ 2 = diagCost (D G i.val) := ss (d i.val)
        rw [← l];field_simp;ring
      rw [if_neg e, if_neg (show i.val ≠ j.val from fun h => e (Subtype.ext h))]
      field_simp;ring
    have factor : minor (pinnedGraph G) S = (∏ i ∈ S, diagCost (D G i)) * B.det := by
      rw [minor,eq,det_mul,det_mul,det_diagonal,mul_right_comm,← sq,← prod_pow]
      rw [prod_subtype S (fun i => Iff.rfl) (fun i => diagCost (D G i))]
      congr 1
      exact prod_congr rfl (fun i _ => ss (d i.val))
    have b := prod_pos (s:=S) (fun i _ => dc_pos (d i))
    refine ⟨factor.symm ▸ mul_pos b a.1,?_⟩
    rw [credit,factor,log_mul b.ne' a.1.ne',Real.log_prod _ _ (fun i _ => (dc_pos (d i)).ne'),
      sum_sub_distrib,← mul_sum]
    have h := a.2
    rw [← sum_subtype S (fun _ => Iff.rfl) (fun i => w (D G i)/D G i)] at h
    linarith
  refine ⟨d,?_,fun s => (claim s).1,fun s => (claim s).2⟩
  intro i;simp [pinnedGraph,Palette.adjacent,Four.loop]

variable {A M : Matrix V V ℝ} {d : V → ℝ} {S : Finset V} {i : V}

lemma Funded.pivot_pos (b : Funded A d) (h : Reduced A M S) (hi : i ∉ S) :
    0 < M i i := by
  have e := b.pos (insert i S)
  rw [h.pivot_eq hi] at e
  exact pos_of_mul_pos_right e (b.pos _).le

lemma Funded.delta (b : Funded A d) (h : Reduced A M S) (hi : i ∉ S) :
    credit A d (insert i S) = credit A d S + (2*(w (d i)/d i) - log (diagCost (d i)/M i i)) := by
  have p := b.pivot_pos h hi
  rw [credit,credit,sum_insert hi,h.pivot_eq hi,log_mul (b.pos _).ne' p.ne',
    log_div (dc_pos (b.deg i)).ne' p.ne']
  ring

def charge (r B u : ℝ) := r/2 + B*u
def logCost (L r B p : ℝ) := L - r/2 * log p + B/(1+p)
def target (L r B d : ℝ) := L - r/2 * log d + (r*log d + (r+3*B))/d

lemma spend (b : Funded A d) (h : Reduced A M S) (hi : i ∉ S)
    (cap : M i i ≤ diagCost (d i)) (L r B u : ℝ) (hr : 0 ≤ r) (hb : 0 ≤ B)
    (hu : 1/w (d i) ≤ u) :
    logCost L r B (M i i) + charge r B (1/w (d i)) * credit A d (insert i S) ≤
      target L r B (d i) + charge r B u * credit A d S := by
  have p := b.pivot_pos h hi
  have a := b.deg i
  have dp : 0 < d i := by linarith
  have wp : 0 < w (d i) := by linarith [wge a]
  have m : B/(1+M i i) ≤ B*(1/d i + (1/w (d i))*log (diagCost (d i)/M i i)) := by
    rw [div_eq_mul_one_div B]
    exact mul_le_mul_of_nonneg_left (finePivot _ _ a p cap) hb
  have l := mul_le_mul_of_nonneg_left (log_le_log dp
    (show d i ≤ diagCost (d i) from le_add_of_nonneg_right (by positivity))) (show 0 ≤ r/2 by positivity)
  have z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hb) (b.bound S)
  have f : 1/w (d i)*(w (d i)/d i) = 1/d i := by field_simp
  rw [b.delta h hi]
  rw [log_div (dc_pos a).ne' p.ne'] at m ⊢
  unfold logCost charge target
  have k := congrArg (fun x => 2*B*x) f
  have id : w (d i)/d i = 1/d i + log (d i)/d i := by rw [w,add_div]
  have t := congrArg (fun x => r*x) id
  dsimp only at k t
  simp only [div_eq_mul_inv] at m k t z ⊢
  linarith only [m,l,z,k,t]
end Ice
